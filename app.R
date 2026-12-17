## OUTWARD FACING ##
# ---- Libraries ----
library(shiny)
library(pdftools)
library(officer)
library(dplyr)
library(tidytext)
library(tidyr)
library(stringr)
library(ggplot2)
library(scales)
library(topicmodels)
library(tm)
library(text2vec)
library(readxl)
library(purrr)
library(DT)
library(tibble)
library(janitor)
library(rlang)
library(tidyselect)
library(philentropy)  # JSD
library(broom)
library(ollamar)

`%||%` <- function(x, y) if (is.null(x)) y else x

.sort_sample_requests <- function(paths) {
  filenames <- tolower(basename(paths))
  is_sample <- grepl("^sample_request_[0-9]+\\.", filenames)
  sample_numbers <- rep(NA_integer_, length(paths))
  sample_numbers[is_sample] <- as.integer(sub(
    "^sample_request_([0-9]+)\\..*$", "\\1", filenames[is_sample]
  ))
  paths[order(is.na(sample_numbers), sample_numbers, filenames)]
}

# ---- Stopwords ----
data("stop_words")
default_stopwords <- local({
  df <- tryCatch(read.csv("bio_stats_stop_words.csv", stringsAsFactors = FALSE),
                 error = function(e) data.frame(word = character(0)))
  names(df) <- tolower(trimws(names(df)))
  if (!"word" %in% names(df)) df <- tibble::tibble(word = character(0))
  df |> dplyr::transmute(word = tolower(trimws(word))) |> dplyr::distinct()
})

# ---- Helpers: IDs, readers, cleaners ----
.clean_name <- function(x) {
  x <- gsub("\\s{2,}", " ", x)
  trimws(x)
}

# Read a single DOCX into one big string (improved version)
read_docx_to_text <- function(path) {
  doc <- tryCatch(officer::read_docx(path), error = function(e) NULL)
  if (is.null(doc)) return("")
  text <- officer::docx_summary(doc) |>
    dplyr::filter(content_type %in% c("paragraph", "table cell")) |>
    dplyr::pull(text) |>
    paste(collapse = "\n")
  text <- iconv(text, from = "", to = "UTF-8", sub = "")
  if (is.na(text)) return("")
  text
}

# Read plain-text files while handling common UTF-8 and UTF-16 encodings.
read_txt_to_text <- function(path) {
  bytes <- tryCatch(
    readBin(path, what = "raw", n = file.info(path)$size),
    error = function(e) raw(0)
  )
  prefix <- head(bytes, 200L)
  ints <- as.integer(prefix)
  encoding <- if (length(ints) >= 2L && identical(ints[1:2], c(255L, 254L))) {
    "UTF-16LE"
  } else if (length(ints) >= 2L && identical(ints[1:2], c(254L, 255L))) {
    "UTF-16BE"
  } else if (length(ints) >= 4L && mean(ints[seq(2L, length(ints), by = 2L)] == 0L) > 0.3) {
    "UTF-16LE"
  } else if (length(ints) >= 4L && mean(ints[seq(1L, length(ints), by = 2L)] == 0L) > 0.3) {
    "UTF-16BE"
  } else {
    "UTF-8"
  }
  if (encoding %in% c("UTF-16LE", "UTF-16BE")) {
    lines <- readLines(path, warn = FALSE, encoding = encoding)
    return(paste(lines, collapse = "\n"))
  }

  if (length(bytes) >= 3L && identical(as.integer(bytes[1:3]), c(239L, 187L, 191L))) {
    bytes <- bytes[-(1:3)]
  }
  text <- rawToChar(bytes)
  utf8_text <- iconv(text, from = "UTF-8", to = "UTF-8", sub = NA)
  if (is.na(utf8_text)) {
    utf8_text <- iconv(text, from = "windows-1252", to = "UTF-8", sub = "")
  }
  gsub("\r\n?", "\n", utf8_text)
}

# Extract description section from improved CB request PDFs
extract_description_section <- function(full_text) {
  if (is.null(full_text) || !nzchar(full_text)) return("")

  # Capture multiline description text until the next all-caps style field label.
  desc_pattern <- "(?is)\\bdescription\\s*:\\s*(.*?)\\s*(?:\\n\\s*[A-Z][A-Za-z /()&-]{2,}\\s*:|$)"
  m <- stringr::str_match(full_text, stringr::regex(desc_pattern))
  if (!is.na(m[1, 2]) && nzchar(trimws(m[1, 2]))) {
    description <- gsub("\\s+", " ", trimws(m[1, 2]))
    return(description)
  }

  # Fallback: return empty string instead of full text to avoid noise
  return("")
}

# Prioritize TXT files and remove duplicates
prioritize_txt_files <- function(all_files) {
  df <- data.frame(
    path = all_files,
    base_name = tools::file_path_sans_ext(basename(all_files)),
    ext = tolower(tools::file_ext(all_files)),
    stringsAsFactors = FALSE
  )

  df$priority <- ifelse(df$ext == "txt", 1,
                        ifelse(df$ext == "docx", 2, 3))

  df_dedup <- df |>
    group_by(base_name) |>
    slice_min(priority, n = 1, with_ties = FALSE) |>
    ungroup()

  return(df_dedup$path)
}

extract_name_from_text <- function(txt) {
  if (is.null(txt) || !nzchar(txt)) return(NA_character_)
  txt <- gsub("\u00A0", " ", txt, fixed = TRUE)
  txt <- gsub("\r\n?", "\n", txt)
  lines <- strsplit(txt, "\n", fixed = TRUE)[[1]]
  lines <- trimws(lines)
  idx <- which(grepl("\\bNAME\\s*:", lines, ignore.case = TRUE))
  if (length(idx) == 0) return(NA_character_)
  i <- idx[1]
  same_line <- sub("(?i).*\\bNAME\\s*:\\s*", "", lines[i], perl = TRUE) |> trimws()
  if (nzchar(same_line)) return(.clean_name(same_line))
  if (i >= length(lines)) return(NA_character_)
  after <- lines[seq.int(i + 1L, length(lines))]
  j <- which(nzchar(after))[1]
  if (is.na(j)) return(NA_character_)
  .clean_name(after[j])
}

.make_unique_ids <- function(ids) {
  ord <- ave(seq_along(ids), ids, FUN = seq_along)
  ifelse(ord > 1L, paste0(ids, " [", ord, "]"), ids)
}

.normalize_bio_id <- function(ids) {
  tools::file_path_sans_ext(basename(ids)) |>
    stringr::str_replace_all("[_-]+", " ") |>
    stringr::str_squish() |>
    toupper()
}

# Stable public aliases for mapped biosketch files. These aliases become the
# document IDs used throughout the UI, tables, plots, and downloads. For an
# uploaded file outside this mapping, the app uses its extracted person name.
.public_biostatistician_aliases <- c(
  "biostatistician_1.txt" = "BIOSTATISTICIAN 1",
  "updated-biostatistician-1.txt" = "BIOSTATISTICIAN 1 (UPDATED BIOSKETCH)",
  "biostatistician_2.txt" = "BIOSTATISTICIAN 2",
  "biostatistician_3.txt" = "BIOSTATISTICIAN 3",
  "biostatistician_4.txt" = "BIOSTATISTICIAN 4"
)
.public_bio_ids <- function(source_names, fallback_names = NULL) {
  aliases <- unname(.public_biostatistician_aliases[basename(source_names)])
  missing <- is.na(aliases) | aliases == ""
  if (any(missing)) {
    if (is.null(fallback_names)) {
      fallback_names <- basename(source_names)
    }
    invalid <- is.na(fallback_names) | !nzchar(trimws(fallback_names))
    fallback_names[invalid] <- basename(source_names[invalid])
    aliases[missing] <- fallback_names[missing]
  }
  .make_unique_ids(aliases)
}

.public_bio_order <- function(x) {
  numbers <- suppressWarnings(as.integer(stringr::str_extract(x, "[0-9]+")))
  order(ifelse(is.na(numbers), Inf, numbers), x)
}

.sort_public_bios <- function(x) {
  x[.public_bio_order(x)]
}

.bio_display_names <- function(source_names, extracted) {
  fallback <- ifelse(!is.na(extracted) & nzchar(trimws(extracted)),
                     toupper(.clean_name(extracted)), basename(source_names))
  .public_bio_ids(source_names, unname(fallback))
}

.read_biosketch_files <- function(paths_named_vec) {
  if (length(paths_named_vec) == 0) {
    return(tibble::tibble(
      id = character(), biostatistician = character(), text = character(),
      path = character(), filename = character()
    ))
  }
  source_names <- names(paths_named_vec)
  if (is.null(source_names)) source_names <- rep("", length(paths_named_vec))
  missing_names <- is.na(source_names) | source_names == ""
  source_names[missing_names] <- basename(paths_named_vec[missing_names])
  texts <- lapply(paths_named_vec, function(f) {
    ext <- tolower(tools::file_ext(f))
    if (ext == "pdf") {
      paste(pdftools::pdf_text(f), collapse = "\n")
    } else if (ext == "docx") {
      doc <- tryCatch(officer::read_docx(f), error = function(e) NULL)
      if (is.null(doc)) return("")
      officer::docx_summary(doc) |>
        dplyr::filter(content_type %in% c("paragraph", "table cell")) |>
        dplyr::pull(text) |>
        paste(collapse = "\n")
    } else if (ext == "txt") {
      read_txt_to_text(f)
    } else {
      ""
    }
  })
  extracted <- vapply(texts, extract_name_from_text, character(1))
  biostatisticians <- .bio_display_names(source_names, extracted)
  display_ids <- .make_unique_ids(biostatisticians)

  tibble::tibble(
    id = display_ids,
    biostatistician = biostatisticians,
    text = unlist(texts, use.names = FALSE),
    path = unname(paths_named_vec),
    filename = basename(source_names)
  )
}


# ---- Tokenization ----
tokenize_ngrams <- function(df, id_col = "id", text_col = "text", ngrams = c(1,2), stopwords = stop_words) {
  sw <- stopwords |> dplyr::rename(sw = word) |> dplyr::mutate(sw = tolower(trimws(sw)))
  out <- list()
  if (1 %in% ngrams) {
    uni <- df |>
      tidytext::unnest_tokens(output = "word", input = !!rlang::sym(text_col), token = "words") |>
      dplyr::mutate(word = tolower(trimws(word))) |>
      dplyr::anti_join(sw, by = c("word" = "sw")) |>
      dplyr::filter(nchar(word) > 3,
                    !stringr::str_detect(word, "^\\d+$"),
                    !stringr::str_detect(word, "\\b(?:[a-zA-Z0-9_]+\\.){2,}[a-zA-Z0-9_]+\\b")) |>
      dplyr::select(!!rlang::sym(id_col), word)
    out <- c(out, list(uni))
  }
  make_ngrams <- function(n) {
    df |>
      tidytext::unnest_tokens(output = "ng", input = !!rlang::sym(text_col), token = "ngrams", n = n) |>
      tidyr::separate(ng, into = paste0("w", seq_len(n)), sep = " ", remove = FALSE) |>
      dplyr::mutate(across(tidyselect::starts_with("w"), ~ tolower(trimws(.x)))) |>
      dplyr::rowwise() |>
      dplyr::mutate(any_sw = any(c_across(tidyselect::starts_with("w")) %in% sw$sw)) |>
      dplyr::ungroup() |>
      dplyr::filter(!any_sw) |>
      dplyr::filter(
        dplyr::if_all(tidyselect::starts_with("w"), ~ nchar(.x) > 3),
        dplyr::if_all(tidyselect::starts_with("w"), ~ !stringr::str_detect(.x, "^\\d+$")),
        dplyr::if_all(tidyselect::starts_with("w"), ~ !stringr::str_detect(.x, "\\b(?:[a-zA-Z0-9_]+\\.){2,}[a-zA-Z0-9_]+\\b"))
      ) |>
      dplyr::transmute(!!rlang::sym(id_col), word = ng)
  }
  if (2 %in% ngrams) out <- c(out, list(make_ngrams(2)))
  if (3 %in% ngrams) out <- c(out, list(make_ngrams(3)))
  dplyr::bind_rows(out)
}

get_request_tokens <- function(request_corpus, custom_stopwords, ngrams = c(1,2)) {
  request_line <- request_corpus |> unnest_tokens(output = word, input = text, token = "lines")
  request_title <- request_line |> filter(str_detect(word, "^\\[cb-\\d+\\]")) |> select(id, text = word)
  request_description <- request_line |>
    dplyr::group_by(id) |>
    mutate(is_header = str_count(word, "\\S+") == 1,
           section_header = if_else(is_header, word, NA_character_) |> str_trim()) |>
    fill(section_header) |>
    ungroup() |>
    filter(section_header == "description") |>
    select(id, text = word) |>
    filter(!str_detect(text, "^page"), !str_detect(str_trim(text), "description")) |>
    dplyr::ungroup()
  request_paragraph <- request_corpus |>
    filter(str_detect(id, "^Project")) |>
    unnest_tokens(text, text, token = "lines") |>
    dplyr::group_by(id) |>
    mutate(is_header = str_detect(text, "^project \\d+:"),
           section_header = if_else(is_header, text, NA_character_) |> str_trim()) |>
    fill(section_header) |>
    ungroup() |>
    filter(str_detect(section_header, "abstract"), !str_detect(text, "abstract")) |>
    select(id, text) |>
    dplyr::ungroup()
  structured_text <- dplyr::bind_rows(
    request_title,
    request_description,
    request_paragraph
  ) |>
    dplyr::filter(!is.na(text), nzchar(trimws(text))) |>
    dplyr::distinct(id, text)

  # Grant-like and other unstructured requests may not contain the CB,
  # Description, or Project/Abstract markers above. Fall back per request so
  # mixed batches retain structured extraction where available and use the
  # full document only for requests that produced no structured text.
  structured_tokens <- if (nrow(structured_text) > 0) {
    tokenize_ngrams(
      structured_text,
      id_col = "id",
      text_col = "text",
      ngrams = ngrams,
      stopwords = custom_stopwords
    )
  } else {
    tibble::tibble(id = character(), word = character())
  }

  structured_ids <- unique(structured_tokens$id)
  full_document_fallback <- request_corpus |>
    dplyr::filter(!(id %in% structured_ids)) |>
    dplyr::select(id, text) |>
    dplyr::filter(!is.na(text), nzchar(trimws(text)))

  fallback_tokens <- if (nrow(full_document_fallback) > 0) {
    tokenize_ngrams(
      full_document_fallback,
      id_col = "id",
      text_col = "text",
      ngrams = ngrams,
      stopwords = custom_stopwords
    )
  } else {
    tibble::tibble(id = character(), word = character())
  }

  dplyr::bind_rows(structured_tokens, fallback_tokens)
}

parse_biosketch_sections <- function(df, doc_col = "text", id_col = "id") {
  df |>
    unnest_tokens(output = "text", input = !!sym(doc_col), token = "lines", to_lower = FALSE) |>
    mutate(
      text = stringr::str_squish(stringr::str_replace_all(text, "\u00A0", " ")),
      heading_text = stringr::str_to_lower(text),
      heading_text = stringr::str_replace(heading_text, "^\\s*(?:[a-d]|[ivx]+|\\d+)\\s*[\\.)]\\s*", ""),
      heading_text = stringr::str_replace(heading_text, "^\\s*\\*+\\s*", ""),
      heading_text = stringr::str_replace(heading_text, "\\s*:\\s*$", ""),
      heading_text = stringr::str_squish(heading_text),
      matched_section = case_when(
        stringr::str_detect(heading_text, "^personal statement\\b") ~ "Personal Statement",
        stringr::str_detect(heading_text, "^contributions? to science\\b") ~ "Contributions to Science",
        stringr::str_detect(heading_text, "^products\\b") ~ "Products",
        stringr::str_detect(
          heading_text,
          paste(
            "^identifying information\\b",
            "^name\\b",
            "^persistent identifier\\b",
            "^position title\\b",
            "^organization and location\\b",
            "^professional preparation\\b",
            "^appointments? and positions\\b",
            "^education/training\\b",
            "^positions, scientific appointments, and honors\\b",
            "^positions and scientific appointments\\b",
            "^honors\\b",
            "^research support\\b",
            "^scholastic performance\\b",
            "^certification\\b",
            "^signature\\b",
            "^privacy act and burden statement\\b",
            sep = "|"
          )
        ) ~ "Other",
        TRUE ~ NA_character_
      ),
      section_header = if_else(is.na(matched_section), NA_character_, matched_section)
    ) |>
    group_by(!!sym(id_col)) |>
    fill(section_header) |>
    ungroup() |>
    filter(str_trim(text) != "") |>
    select(!!sym(id_col), text, section_header)
}

clean_biosketch_tokens <- function(df, id_col = "id", text_col = "text",
                                   keep_sections = c("Personal Statement", "Contributions to Science", "Products"),
                                   custom_stopwords = stop_words,
                                   ngrams = c(1,2)) {
  df_section <- parse_biosketch_sections(df, doc_col = text_col, id_col = id_col) |>
    filter(section_header %in% keep_sections) |>
    select(!!sym(id_col), text)
  tokenize_ngrams(df_section, id_col = id_col, text_col = "text",
                  ngrams = ngrams, stopwords = custom_stopwords)
}

.extract_requested_collaborator <- function(txt) {
  if (is.null(txt) || is.na(txt) || !nzchar(txt)) return(NA_character_)
  lines <- unlist(strsplit(gsub("\r\n?", "\n", txt), "\n", fixed = TRUE))
  lines <- stringr::str_squish(lines)
  clean_value <- function(value) {
    value <- stringr::str_squish(value)
    if (!nzchar(value)) return(NA_character_)
    if (stringr::str_detect(value, stringr::regex("^(none|no specific|n/?a|not specified)\\b", ignore_case = TRUE))) {
      return("NONE")
    }
    toupper(value)
  }
  patterns <- c(
    "(?i)^(?:requested|preferred)\\s*(?:(?:collaborator|biostatistician|statistician)(?:\\(s\\)|s)?\\s*)?[:\\-]\\s*(.+)$",
    "(?i)^(?:(?:collaborator|biostatistician|statistician)(?:\\(s\\)|s)?)\\s+(?:requested|preferred)\\s*[:\\-]\\s*(.+)$"
  )
  for (pattern in patterns) {
    match <- stringr::str_match(lines, pattern)
    values <- stringr::str_squish(match[, 2])
    values <- values[!is.na(values) & nzchar(values)]
    if (length(values) > 0) {
      return(clean_value(values[[1]]))
    }
  }
  # Jira's two-column PDF layout can extract the value beside "Requested"
  # before the wrapped "Collaborators:" label on the following line.
  requested_value_match <- stringr::str_match(lines, "(?i)^(requested|preferred)\\s+(.+)$")
  requested_value_indices <- which(!is.na(requested_value_match[, 2]))
  for (request_index in requested_value_indices) {
    following_indices <- which(seq_along(lines) > request_index & nzchar(lines))
    if (length(following_indices) == 0) next
    collaborator_label_index <- following_indices[[1]]
    if (stringr::str_detect(
      lines[[collaborator_label_index]],
      "(?i)^(collaborator|biostatistician|statistician)(?:\\(s\\)|s)?\\s*:$"
    )) {
      return(clean_value(requested_value_match[request_index, 3]))
    }
  }
  split_label_indices <- which(stringr::str_detect(lines, "(?i)^(requested|preferred)\\s*:?$"))
  for (request_index in split_label_indices) {
    following_indices <- which(seq_along(lines) > request_index & nzchar(lines))
    if (length(following_indices) < 2) next
    collaborator_label_index <- following_indices[[1]]
    if (!stringr::str_detect(
      lines[[collaborator_label_index]],
      "(?i)^(collaborator|biostatistician|statistician)(?:\\(s\\)|s)?\\s*:$"
    )) next
    value_indices <- following_indices[following_indices > collaborator_label_index]
    if (length(value_indices) > 0) {
      return(clean_value(lines[[value_indices[[1]]]]))
    }
  }
  label_only <- stringr::str_detect(
    lines,
    "(?i)^(?:(?:requested|preferred)\\s*(?:(?:collaborator|biostatistician|statistician)(?:\\(s\\)|s)?)?|(?:(?:collaborator|biostatistician|statistician)(?:\\(s\\)|s)?)\\s+(?:requested|preferred))\\s*[:\\-]\\s*$"
  )
  label_index <- which(label_only)[1]
  if (!is.na(label_index) && label_index < length(lines)) {
    following <- lines[(label_index + 1L):length(lines)]
    following <- following[nzchar(following)]
    if (length(following) > 0) return(clean_value(following[[1]]))
  }
  NA_character_
}

.collaborator_key <- function(x) {
  x <- as.character(x)
  x[is.na(x)] <- ""
  x <- iconv(x, from = "", to = "ASCII//TRANSLIT", sub = "")
  x[is.na(x)] <- ""
  cleaned <- x |>
    toupper() |>
    stringr::str_replace_all("[^A-Z0-9]+", " ") |>
    stringr::str_squish()

  vapply(cleaned, function(value) {
    public_match <- stringr::str_match(
      value,
      "^BIOSTATISTICIAN\\s+([0-9]+)(?:\\s+UPDATED\\s+BIOSKETCH)?$"
    )[, 2]
    if (!is.na(public_match)) return(paste("BIOSTATISTICIAN", public_match))
    tokens <- unlist(strsplit(value, "\\s+"))
    tokens <- tokens[!tokens %in% c("DR", "MR", "MS", "MRS", "PHD", "MD") & nchar(tokens) > 1L]
    paste(sort(unique(tokens)), collapse = " ")
  }, character(1), USE.NAMES = FALSE)
}

get_biostatistician <- function(request_corpus, document = "id", word = "word", num_authors = 2) {
  request_corpus |>
    dplyr::transmute(
      id = .data[[document]],
      biostatistician = vapply(text, .extract_requested_collaborator, character(1))
    ) |>
    dplyr::filter(!is.na(biostatistician), nzchar(biostatistician)) |>
    dplyr::distinct(id, .keep_all = TRUE)
}



# ==== Improved CB Requests Analysis ===================================
analyze_improved_cb_requests_shiny <- function(req_texts_df,
                                              bios_texts_df,
                                              model = "snowflake-arctic-embed2:latest",
                                              embedding_cache = NULL) {

  # Validate input data
  if (is.null(req_texts_df) || nrow(req_texts_df) == 0) {
    return(list(error = "No request texts provided"))
  }

  if (is.null(bios_texts_df) || nrow(bios_texts_df) == 0) {
    return(list(error = "No biosketch texts provided"))
  }

  # Use uploaded request texts directly
  improved_reqs <- data.frame(
    id = req_texts_df$id,
    text = req_texts_df$text,
    bundled = req_texts_df$.bundled %||% FALSE,
    stringsAsFactors = FALSE
  )

  # For improved CB analysis, we'll try to extract descriptions if the text looks like a full PDF
  # Otherwise, we'll use the text as-is
  improved_reqs$text <- sapply(improved_reqs$text, function(txt) {
    # If text is very long (likely full PDF), try to extract description
    if (nchar(txt) > 2000 && str_detect(txt, "(?i)description\\s*:")) {
      desc <- extract_description_section(txt)
      if (nchar(desc) > 0) {
        return(desc)
      }
    }
    # Otherwise use the text as-is
    return(txt)
  })

  # Filter out empty texts
  valid_text <- nchar(trimws(improved_reqs$text)) > 0
  improved_reqs <- improved_reqs[valid_text, ]

  if (nrow(improved_reqs) == 0) {
    return(list(error = "No valid request texts found after processing"))
  }

  # Use provided biosketches
  bios_tbl <- data.frame(
    id = bios_texts_df$id,
    biostatistician = bios_texts_df$biostatistician,
    text = bios_texts_df$text,
    bundled = bios_texts_df$.bundled %||% FALSE,
    stringsAsFactors = FALSE
  )

  # Filter out empty texts
  bios_tbl <- bios_tbl[nchar(trimws(bios_tbl$text)) > 0, ]

  if (nrow(bios_tbl) == 0) {
    return(list(error = "No biosketch texts with content found"))
  }

  # Generate embeddings
  tryCatch({
    req_emb <- llm_embed_texts(
      text_vec = improved_reqs$text,
      doc_ids = improved_reqs$id,
      model = model,
      strip_jira_header = FALSE,
      cache = embedding_cache,
      bundled = improved_reqs$bundled
    )

    bio_emb <- llm_embed_texts(
      text_vec = bios_tbl$text,
      doc_ids = bios_tbl$id,
      model = model,
      strip_jira_header = FALSE,
      cache = embedding_cache,
      bundled = bios_tbl$bundled
    )

    # Calculate cosine similarity
    cos_mat <- text2vec::sim2(
      x = req_emb,
      y = bio_emb,
      method = "cosine",
      norm = "l2"
    )

    # Convert to tidy format
    cos_df <- as.data.frame(cos_mat) |>
      tibble::rownames_to_column("Request") |>
      tidyr::pivot_longer(
        cols = -Request,
        names_to = "Biosketch",
        values_to = "Cosine"
      )

    # For uploaded requests, we don't have predefined biostatistician names for accuracy calculation
    # So we'll focus on similarity rankings instead

    # Get best matches for each request
    best_matches <- cos_df |>
      group_by(Request) |>
      slice_max(Cosine, n = 1, with_ties = FALSE) |>
      ungroup()

    # Since we don't have ground truth for uploaded files, we'll report the matching quality
    # based on similarity scores rather than accuracy
    overall_avg_similarity <- mean(best_matches$Cosine, na.rm = TRUE) * 100

    # Top matches
    top_matches <- cos_df |>
      arrange(desc(Cosine)) |>
      head(20) |>
      mutate(Cosine = round(Cosine, 3))

    # Request-level similarity summary
    request_summary <- best_matches |>
      mutate(Cosine = round(Cosine, 3)) |>
      arrange(desc(Cosine)) |>
      select(Request, Best_Match = Biosketch, Similarity = Cosine)

    return(list(
      overall_avg_similarity = overall_avg_similarity,
      request_summary = request_summary,
      top_matches = top_matches,
      full_similarity_matrix = cos_df,
      improved_requests = improved_reqs,
      biosketches = bios_tbl
    ))

  }, error = function(e) {
    return(list(error = paste("Error in embedding analysis:", e$message)))
  })
}

# ==== Embedding helpers (ollamar) ===================================
# Improved embedding function from improved_embedding_analysis.R
embedding_dimension_for_model <- function(model) {
  dplyr::case_when(
    model %in% c(
      "bge-m3:latest",
      "mxbai-embed-large:latest",
      "snowflake-arctic-embed2:latest",
      "nomic-embed-text:latest"
    ) ~ 1024L,
    model == "nomic-embed-text-v2-moe:latest" ~ 768L,
    TRUE ~ 1024L
  )
}

# Split at sentence endings when possible, keeping every word in one chunk.
split_embedding_chunks <- function(text, max_words = 300L) {
  words <- strsplit(trimws(text), "[[:space:]]+", perl = TRUE)[[1]]
  chunks <- character()
  start <- 1L
  while (start <= length(words)) {
    end <- min(start + max_words - 1L, length(words))
    if (end < length(words)) {
      sentence_ends <- which(grepl("[.!?][\"')]*$", words[start:end]))
      if (length(sentence_ends)) end <- start + tail(sentence_ends, 1L) - 1L
    }
    chunks <- c(chunks, paste(words[start:end], collapse = " "))
    start <- end + 1L
  }
  chunks
}

# Include Ollama's response body when httr2 otherwise reports only HTTP 400.
embedding_error_message <- function(error) {
  detail <- conditionMessage(error)
  if (inherits(error$response, "httr2_response")) {
    body <- tryCatch(
      httr2::resp_body_json(error$response, simplifyVector = FALSE),
      error = function(e) NULL
    )
    if (is.list(body) && is.character(body$error) && length(body$error) == 1L) {
      detail <- paste(detail, body$error)
    }
  }
  detail
}

embed_document_chunk <- function(text, model, document, chunk, allow_split = TRUE) {
  words <- strsplit(text, "[[:space:]]+", perl = TRUE)[[1]]
  result <- tryCatch(
    ollamar::embed(model = model, input = text, truncate = !allow_split),
    error = function(e) e
  )
  if (inherits(result, "error")) {
    detail <- embedding_error_message(result)
    length_error <- grepl(
      paste(
        "input length exceeds",
        "exceeds? (the )?(maximum |model.?s? )?context",
        "context (length|window).*(exceed|limit)",
        "too many tokens",
        "input.*too long",
        sep = "|"
      ),
      detail, ignore.case = TRUE
    )
    if (allow_split && length_error && length(words) > 1L) {
      midpoint <- length(words) %/% 2L
      message("Splitting ", document, ", chunk ", chunk,
              " after a context-length error (", length(words), " words).")
      return(c(
        embed_document_chunk(
          paste(words[seq_len(midpoint)], collapse = " "),
          model, document, paste0(chunk, ".1")
        ),
        embed_document_chunk(
          paste(words[seq.int(midpoint + 1L, length(words))], collapse = " "),
          model, document, paste0(chunk, ".2")
        )
      ))
    }
    stop("Could not embed ", document, ", chunk ", chunk,
         " (", length(words), " words), using model '", model, "'. ",
         detail, call. = FALSE)
  }

  # Accept ollamar's matrix and both Ollama API response formats.
  if (is.list(result) && "embeddings" %in% names(result)) {
    result <- unlist(result$embeddings[[1]], use.names = FALSE)
  } else if (is.list(result) && "embedding" %in% names(result)) {
    result <- unlist(result$embedding, use.names = FALSE)
  }
  if (!is.numeric(result) || !length(result) ||
      any(!is.finite(result)) || sum(result^2) <= 0) {
    stop("Invalid or empty embedding for ", document, ", chunk ", chunk,
         ", using model '", model, "'.", call. = FALSE)
  }
  list(list(vector = as.numeric(result), word_count = length(words)))
}

# Replacing an installed model tag invalidates its previously saved vectors.
embedding_model_digest <- function(model) {
  catalog <- tryCatch(ollamar::list_models(output = "jsonlist"), error = function(e) NULL)
  for (entry in catalog$models) {
    if (model %in% c(entry$name, entry$model) &&
        is.character(entry$digest) && length(entry$digest) == 1L &&
        !is.na(entry$digest) && nzchar(entry$digest)) {
      return(entry$digest)
    }
  }
  NULL
}

cached_document_embedding <- function(text, model, chunk_words, bundled, cache, compute) {
  if (is.null(cache$model_digest)) return(compute())

  key <- digest::digest(
    list(schema = 1L, model = model, digest = cache$model_digest,
         chunk_words = as.integer(chunk_words), text = enc2utf8(text)),
    algo = "sha256"
  )
  if (!bundled) {
    if (!exists(key, envir = cache$session, inherits = FALSE)) {
      assign(key, compute(), envir = cache$session)
    }
    return(get(key, envir = cache$session, inherits = FALSE))
  }

  if (!nzchar(cache$directory)) return(compute())
  path <- file.path(cache$directory, paste0(key, ".rds"))
  if (file.exists(path)) {
    vector <- tryCatch(suppressWarnings(readRDS(path)), error = function(e) NULL)
    if (is.numeric(vector) && is.null(dim(vector)) && length(vector) &&
        all(is.finite(vector)) && any(vector != 0)) return(vector)
  }

  vector <- compute()
  # A cache write failure must not interrupt matching.
  tryCatch({
    suppressWarnings(dir.create(cache$directory, recursive = TRUE, mode = "0700"))
    if (dir.exists(cache$directory)) {
      temporary <- tempfile(".embedding-", tmpdir = cache$directory)
      on.exit(unlink(temporary), add = TRUE)
      saveRDS(vector, temporary)
      suppressWarnings(file.rename(temporary, path))
    }
  }, error = function(e) NULL)
  vector
}


llm_embed_texts <- function(text_vec, doc_ids = NULL, model = "snowflake-arctic-embed2:latest",
                           normalize = TRUE, strip_jira_header = TRUE,
                           chunk_words = 300L, cache = NULL,
                           bundled = rep(FALSE, length(text_vec))) {
  if (!length(text_vec)) return(matrix(numeric(), 0, 0))
  if (!is.null(doc_ids) && length(doc_ids) != length(text_vec)) {
    stop("Document identifiers do not match the number of texts.")
  }
  if (length(chunk_words) != 1L || !is.finite(chunk_words) ||
      chunk_words < 1 || chunk_words != floor(chunk_words)) {
    stop("Chunk size must be a positive whole number of words.")
  }
  clean_texts <- gsub("[[:space:]]+", " ", trimws(text_vec))
  if (anyNA(clean_texts) || any(!nzchar(clean_texts))) {
    stop("An embedding document is empty. Remove empty documents and try again.")
  }

  chunked_models <- c(
    "nomic-embed-text:latest",
    "mxbai-embed-large:latest",
    "nomic-embed-text-v2-moe:latest"
  )
  use_chunks <- model %in% chunked_models
  embeddings <- lapply(seq_along(clean_texts), function(i) {
    document <- if (is.null(doc_ids)) paste("document", i) else paste0("document '", doc_ids[i], "'")
    cached_document_embedding(
      clean_texts[i], model, chunk_words, isTRUE(bundled[i]), cache,
      compute = function() {
        chunks <- if (use_chunks) {
          split_embedding_chunks(clean_texts[i], max_words = chunk_words)
        } else {
          clean_texts[i]
        }
        parts <- do.call(c, lapply(seq_along(chunks), function(chunk) {
          embed_document_chunk(
            chunks[chunk], model, document, as.character(chunk),
            allow_split = use_chunks
          )
        }))
        vectors <- lapply(parts, function(part) part$vector)
        if (length(unique(lengths(vectors))) != 1L) {
          stop("The model returned inconsistent chunk embedding sizes for ",
               document, ".", call. = FALSE)
        }
        message("Embedded ", document, " using ", length(parts),
                " chunk(s) with ", model, ".")
        if (length(parts) == 1L) return(vectors[[1]])

        # Weight by word count, including smaller pieces created by retries.
        weights <- vapply(parts, function(part) part$word_count, integer(1))
        chunk_matrix <- do.call(rbind, vectors)
        colSums(sweep(chunk_matrix, 1, weights, "*")) / sum(weights)
      }
    )
  })
  if (length(unique(lengths(embeddings))) != 1L) {
    stop("The model returned inconsistent embedding sizes. Matching was stopped.")
  }
  emb_matrix <- do.call(rbind, embeddings)
  norms <- sqrt(rowSums(emb_matrix^2))
  if (any(!is.finite(norms)) || any(norms <= 0)) {
    stop("A combined document embedding is invalid. Matching was stopped.")
  }
  if (normalize) emb_matrix <- emb_matrix / norms
  if (!is.null(doc_ids)) rownames(emb_matrix) <- doc_ids
  emb_matrix
}

# Function to analyze improved CB requests from directory (original workflow)
analyze_improved_cb_requests_from_dir <- function(improved_dir, bio_dir, model = "snowflake-arctic-embed2:latest") {
  if (!dir.exists(improved_dir)) {
    return(list(error = paste("Improved CB requests directory not found:", improved_dir)))
  }

  # Read improved CB request PDFs
  files <- list.files(improved_dir, pattern = "\\.(pdf|PDF)$", full.names = TRUE, ignore.case = TRUE)

  if (length(files) == 0) {
    return(list(error = paste("No request PDFs found in:", improved_dir)))
  }

  # Process PDFs and extract descriptions
  improved_reqs <- data.frame(
    id = basename(files),
    path = files,
    stringsAsFactors = FALSE
  )

  # Extract descriptions
  improved_reqs$text <- sapply(improved_reqs$path, function(f) {
    full_text <- paste(pdftools::pdf_text(f), collapse = "\n")
    extract_description_section(full_text)
  })

  # Extract biostatistician names from filenames
  improved_reqs$biostat_name <- str_extract(improved_reqs$id, "(?<=_)[^_]+(?=_improved\\.pdf)")

  # Remove rows with missing biostatistician names or empty text
  valid_biostat <- !is.na(improved_reqs$biostat_name)
  valid_text <- nchar(trimws(improved_reqs$text)) > 0

  improved_reqs <- improved_reqs[valid_biostat & valid_text, ]

  if (nrow(improved_reqs) == 0) {
    return(list(error = "No valid improved requests found"))
  }

  # Read biosketches
  if (!dir.exists(bio_dir)) {
    return(list(error = paste("Biosketch directory not found:", bio_dir)))
  }

  all_bio_files <- list.files(bio_dir, pattern = "\\.(txt|pdf|docx)$", full.names = TRUE, ignore.case = TRUE)
  bio_files_clean <- prioritize_txt_files(all_bio_files)

  if (length(bio_files_clean) == 0) {
    return(list(error = "No biosketch files found"))
  }

  # Read biosketch content
  bios_tbl <- .read_biosketch_files(bio_files_clean)
  bios_tbl <- bios_tbl[nchar(trimws(bios_tbl$text)) > 0, ]

  if (nrow(bios_tbl) == 0) {
    return(list(error = "No biosketch files with content found"))
  }

  # Generate embeddings
  tryCatch({
    req_emb <- llm_embed_texts(
      text_vec = improved_reqs$text,
      doc_ids = improved_reqs$id,
      model = model,
      strip_jira_header = FALSE
    )

    bio_emb <- llm_embed_texts(
      text_vec = bios_tbl$text,
      doc_ids = bios_tbl$id,
      model = model,
      strip_jira_header = FALSE
    )

    # Calculate cosine similarity
    cos_mat <- text2vec::sim2(
      x = req_emb,
      y = bio_emb,
      method = "cosine",
      norm = "l2"
    )

    # Convert to tidy format
    cos_df <- as.data.frame(cos_mat) |>
      tibble::rownames_to_column("Request") |>
      tidyr::pivot_longer(
        cols = -Request,
        names_to = "Biosketch",
        values_to = "Cosine"
      )

    # Add biostatistician names
    cos_df$req_biostat <- improved_reqs$biostat_name[match(cos_df$Request, improved_reqs$id)]

    # Analyze accuracy
    accuracy_results <- cos_df |>
      group_by(Request) |>
      slice_max(Cosine, n = 1, with_ties = FALSE) |>
      mutate(
        correct_match = nzchar(.collaborator_key(req_biostat)) &
          .collaborator_key(req_biostat) ==
          .collaborator_key(tools::file_path_sans_ext(basename(Biosketch)))
      )

    # Calculate overall accuracy
    overall_accuracy <- mean(accuracy_results$correct_match, na.rm = TRUE) * 100

    # Top matches
    top_matches <- cos_df |>
      arrange(desc(Cosine)) |>
      head(20) |>
      mutate(Cosine = round(Cosine, 3))

    # Accuracy by biostatistician
    biostat_accuracy <- accuracy_results |>
      group_by(req_biostat) |>
      summarise(
        total_requests = n(),
        correct_matches = sum(correct_match, na.rm = TRUE),
        accuracy_pct = round(mean(correct_match, na.rm = TRUE) * 100, 1),
        avg_similarity = round(mean(Cosine, na.rm = TRUE), 3),
        .groups = "drop"
      ) |>
      arrange(desc(accuracy_pct))

    return(list(
      overall_accuracy = overall_accuracy,
      biostat_accuracy = biostat_accuracy,
      top_matches = top_matches,
      full_similarity_matrix = cos_df,
      improved_requests = improved_reqs,
      biosketches = bios_tbl
    ))

  }, error = function(e) {
    return(list(error = paste("Error in embedding analysis:", e$message)))
  })
}

# ---- LDA wrapper ----
run_lda_full <- function(dtm, k, control = list(), seed = 1234,
                         font_size = 16, top_n = 8) {
  validate(need(length(k) == 1 && is.finite(k) && k >= 2 && k == floor(k),
                "Enter a whole number of topics of at least 2."))
  validate(need(length(top_n) == 1 && is.finite(top_n) && top_n >= 1 && top_n == floor(top_n),
                "Enter a positive whole number of top terms."))
  if (nrow(dtm) == 0 || ncol(dtm) == 0) {
    return(list(
      lda_model = NULL, beta_tbl = tibble(), gamma_tbl = tibble(),
      doc_topic = matrix(0, 0, 0), topic_top_terms = tibble(),
      top_terms_plot = ggplot() + ggtitle("No terms"),
      gamma_plot = ggplot() + ggtitle("No gamma"),
      confusion_plot = ggplot() + ggtitle("No assignments")
    ))
  }
  if (is.null(control$seed)) control$seed <- seed

  lda_model <- topicmodels::LDA(dtm, k = k, method = "Gibbs", control = control)
  post <- topicmodels::posterior(lda_model)
  doc_topic <- post$topics
  rownames(doc_topic) <- rownames(dtm)

  beta_tbl  <- broom::tidy(lda_model, matrix = "beta")
  gamma_tbl <- broom::tidy(lda_model, matrix = "gamma")

  topic_top_terms <- beta_tbl |>
    group_by(topic) |>
    slice_max(beta, n = max(1, as.integer(top_n))) |>
    summarize(top_terms = paste(term[order(-beta)], collapse = ", "), .groups = "drop")

  top_terms_plot <- beta_tbl |>
    group_by(topic) |>
    slice_max(beta, n = max(1, as.integer(top_n))) |>
    ungroup() |>
    arrange(topic, -beta) |>
    mutate(term = reorder_within(term, beta, topic)) |>
    ggplot(aes(beta, term, fill = factor(topic))) +
    geom_col(show.legend = FALSE) +
    facet_wrap(~ topic, scales = "free") +
    scale_y_reordered() +
    labs(title = paste("Top terms for k =", k, "(Gibbs)")) +
    theme_minimal(base_size = font_size)

  assignments <- broom::augment(lda_model, data = dtm)
  consensus <- gamma_tbl |>
    group_by(document) |>
    slice_max(gamma, n = 1, with_ties = FALSE) |>
    ungroup() |>
    transmute(consensus = document, topic)
  assignments <- assignments |> inner_join(consensus, by = c(".topic" = "topic"), relationship = "many-to-many")

  confusion_data <- assignments |>
    count(document, consensus, wt = count) |>
    group_by(document) |>
    mutate(percent = n / sum(n)) |>
    ungroup() |>
    complete(document, consensus, fill = list(n = 0, percent = 0))

  confusion_plot <- ggplot(confusion_data, aes(x = consensus, y = document, fill = percent)) +
    geom_tile(color = "white") +
    scale_fill_gradient2(high = "darkred", labels = scales::percent_format()) +
    labs(x = "Doc. words were assigned to", y = "Doc. words came from", fill = "% of assignments") +
    theme_minimal(base_size = font_size) +
    theme(axis.text.x = element_text(angle = 45, hjust = 1))

  list(
    lda_model = lda_model,
    beta_tbl = beta_tbl,
    gamma_tbl = gamma_tbl,
    doc_topic = doc_topic,
    topic_top_terms = topic_top_terms,
    top_terms_plot = top_terms_plot,
    gamma_plot = ggplot(gamma_tbl, aes(factor(topic), gamma)) +
      geom_boxplot() + facet_wrap(~document, scales = "free_y") +
      labs(x = "Topic", y = expression(gamma)) +
      theme_minimal(base_size = font_size),
    confusion_plot = confusion_plot
  )
}

# ---- Jensen–Shannon divergence on topic vectors ----
pairwise_jsd <- function(A, B, eps = 1e-12) {
  A <- sweep(A, 1, rowSums(A), "/"); A[!is.finite(A)] <- 0
  B <- sweep(B, 1, rowSums(B), "/"); B[!is.finite(B)] <- 0
  A <- pmax(A, eps); A <- sweep(A, 1, rowSums(A), "/")
  B <- pmax(B, eps); B <- sweep(B, 1, rowSums(B), "/")
  n <- nrow(A); m <- nrow(B)
  out <- matrix(NA_real_, n, m, dimnames = list(rownames(A), rownames(B)))
  for (i in seq_len(n)) for (j in seq_len(m)) out[i, j] <- philentropy::JSD(rbind(A[i, ], B[j, ]))
  out
}


# Tutorial content shared by both app variants; example defaults differ.
.aid_help <- function(label, explanation) {
  tooltip_id <- paste0("aid-help-", gsub("[^a-z0-9]+", "-", tolower(label)))
  tags$span(
    class = "aid-help-label",
    label,
    tags$span(
      class = "aid-help",
      tags$button(
        type = "button", class = "aid-help-toggle",
        "aria-label" = paste("Help for", label),
        "aria-describedby" = tooltip_id,
        onclick = "event.preventDefault(); event.stopPropagation(); this.focus();",
        onkeydown = "if (event.key === 'Escape') { this.blur(); event.stopPropagation(); }",
        "?"
      ),
      tags$span(
        id = tooltip_id, class = "aid-help-text", role = "tooltip",
        explanation
      )
    )
  )
}

.aid_tutorial <- function(inward = FALSE) {
  control_row <- function(label, meaning, default) {
    tags$tr(tags$td(label), tags$td(meaning), tags$td(default))
  }
  tutorial_link <- function(id, label) {
    tags$li(tags$a(href = paste0("#aid-tutorial-", id), label))
  }
  tags$div(
    class = "aid-tutorial",
    tags$style(HTML("
      .aid-tutorial { max-width: 1180px; padding: 12px 0 28px; }
      .aid-tutorial-intro { margin-bottom: 24px; max-width: 850px; }
      .aid-tutorial-layout {
        display: grid; grid-template-columns: 220px minmax(0, 1fr);
        gap: 28px; align-items: start;
      }
      .aid-tutorial-nav {
        position: sticky; top: 20px; padding: 18px;
        border: 1px solid #ddd; border-radius: 8px; background: #fafafa;
      }
      .aid-tutorial-nav h3 { font-size: 17px; margin: 0 0 12px; }
      .aid-tutorial-nav ul { list-style: none; padding: 0; margin: 0; }
      .aid-tutorial-nav li + li { margin-top: 10px; }
      .aid-tutorial-section {
        border: 1px solid #ddd; border-radius: 8px;
        padding: 22px; margin-bottom: 22px; scroll-margin-top: 20px;
      }
      .aid-tutorial-section > h3:first-child { margin-top: 0; }
      .aid-tutorial-section li { margin-bottom: 8px; }
      .aid-tutorial-section details {
        background: #f7f7f7; border-radius: 6px; padding: 12px;
        overflow-x: auto;
      }
      .aid-tutorial-section summary { cursor: pointer; font-weight: 600; }
      .aid-tutorial-steps { padding-left: 28px; }
      .aid-tutorial-steps li { padding-left: 8px; margin-bottom: 16px; }
      .aid-tutorial-steps li::marker { font-weight: 700; color: #337ab7; }
      .aid-tutorial-example {
        background: #f4f8fc; border-color: #c9dced;
      }
      @media (max-width: 767px) {
        .aid-tutorial-layout { grid-template-columns: minmax(0, 1fr); gap: 18px; }
        .aid-tutorial-nav { position: static; }
        .aid-tutorial-section { padding: 16px; }
      }
    ")),
    tags$div(
      class = "aid-tutorial-intro",
      h2("How to use AID"),
      p("AID compares research requests with potential collaborators' documented expertise and interests. Follow the workflow below to prepare documents, run a matching method, and review potential collaborators.")
    ),
    tags$div(
      class = "aid-tutorial-layout",
      tags$nav(
        class = "aid-tutorial-nav", `aria-label` = "Tutorial sections",
        h3("In this tutorial"),
        tags$ul(
          tutorial_link("start", "Quick start"),
          tutorial_link("development", "Development background"),
          tutorial_link("example", "Try a sample request"),
          tutorial_link("documents", "Prepare documents"),
          tutorial_link("methods", "Matching methods"),
          tutorial_link("lda", "LDA settings"),
          tutorial_link("results", "Read the results"),
          tutorial_link("collaborators", "Requested collaborators"),
          tutorial_link("downloads", "Reference documents"),
          tutorial_link("help", "Troubleshooting")
        )
      ),
      tags$div(
        class = "aid-tutorial-content",
      tags$section(id = "aid-tutorial-start", class = "aid-tutorial-section",
    h3("Quick start"),
    tags$ol(class = "aid-tutorial-steps",
      tags$li("Open the Matching tab and choose a matching engine. Embedding-Based (Semantic) is selected by default."),
      tags$li(if (inward)
        "Upload a research request, or enable Include default requests and select the requests you want to analyze. Default requests start excluded; enabling them does not select individual files automatically."
        else "Upload a research request, or enable Include example requests. Enabling examples selects all available requests; deselect any you do not want to analyze."),
      tags$li(if (inward)
        "Review the default biosketch selections or upload your own. Defaults are included at startup, with the most recent version per person selected. Use Select most recent biosketches to restore that selection; older versions remain available."
        else "Upload biosketches or enable Include example biosketches. Examples start excluded; enabling them selects all available versions. Deselect any documents you do not want to include."),
      tags$li("Choose how many automatic candidates to show, then click Run. Review the Final Decision table and use Download Final Table in Matching to export the results.")
    ),
    actionLink("tutorial_open_matching", "Open Matching", class = "btn btn-primary")
      ),
      tags$section(
        id = "aid-tutorial-development", class = "aid-tutorial-section",
        h3("Development background"),
        p("AID was developed as an R Shiny application using biostatisticians' biosketches and research requests for statistical collaboration. These documents provided the initial setting for developing and comparing the topic-modeling and embedding-based matching methods."),
        p("The bundled fictional reference documents illustrate that workflow. To explore other collaborator groups, provide biosketches or expertise profiles describing their expertise and research requests describing the collaboration needed.")
      ),

      tags$section(
        id = "aid-tutorial-example",
        class = "aid-tutorial-section aid-tutorial-example",
        h3("Try a sample request"),
        tags$ol(
          tags$li(if (inward)
            "In Matching, enable Include default requests and select only sample request 5."
            else "In Matching, enable Include example requests and select only sample request 5."),
          tags$li(if (inward)
            "Keep the default biosketches enabled and click Select most recent biosketches to choose one version per person."
            else "Enable Include example biosketches and select the profiles you want to compare."),
          tags$li("Choose Embedding-Based (Semantic) and a model available on the app host. Set Top N to 3 and click Run."),
          tags$li("Review the ranked candidates in Final Decision and use Download Final Table in Matching to export the results. Repeat with LDA-Based (Topic) to compare the recommendations from the two methods.")
        ),
        p("Use the same selected files when comparing methods. The bundled request and collaborator profiles are fictional examples.")
      ),
      tags$section(id = "aid-tutorial-documents", class = "aid-tutorial-section",
    h3("Prepare your documents"),
    tags$ul(
      tags$li("Uploads accept PDF, DOCX, and TXT files. Use documents with readable, extractable text; a scanned image-only PDF may not provide text for analysis."),
      tags$li("Requests may use a structured JIRA export or a general description of the proposed project and collaboration needed. Include the scientific aims, population, data, and type of expertise or assistance when available."),
      tags$li("Embedding-based matching can use NIH biosketches or other text-based expertise profiles. LDA relies on recognized NIH biosketch sections: Personal Statement, Contributions to Science, and Products."),
      tags$li(if (inward)
        "Collaborator names are read from expected biosketch fields or recognized filenames. If no name can be identified, the filename is displayed."
        else "Mapped example files retain their numbered biostatistician aliases. Unmapped uploads display an extracted name, or the filename when no name is found; arbitrary uploads are not automatically anonymized.")
    )
      ),
      tags$section(id = "aid-tutorial-methods", class = "aid-tutorial-section",
    h3("Choose a matching method"),
    h4("Embedding-Based (Semantic)"),
    p("This method represents extracted document text as numerical vectors, then compares each request with each candidate profile using cosine similarity. Higher cosine similarity indicates greater semantic similarity in that run."),
    p("Choose an available model in Embedding Model. The default is snowflake-arctic-embed2:latest. This method needs an available Ollama service with the selected model installed. If the model is unavailable, contact support; a failed embedding stops matching rather than producing substitute scores."),
    p("nomic-embed-text, mxbai-embed-large, and nomic-embed-text-v2-moe use chunks of up to 300 words. Chunks that exceed the model context are split further. Chunk embeddings are averaged using word-count weights, then normalized to create one embedding per document."),
    h4("LDA-Based (Topic)"),
    p("This method removes stopwords, builds word tokens, and fits a topic model using Gibbs sampling. The joint model uses the selected requests and biosketches. Each document is represented by its proportions across the topics, and candidates are ranked by cosine similarity between those topic proportions."),
    p("The Requests-only LDA section is a separate diagnostic view for refining request stopwords. The final LDA matching uses the joint Requests + Biosketches model.")
      ),
      tags$section(id = "aid-tutorial-lda", class = "aid-tutorial-section",
    h3("Refine LDA settings"),
    p("Start with the defaults, inspect the topic terms and document topic proportions, and adjust settings if the topics do not reflect the scientific content. A topic is learned from the selected documents, so topic labels and results can change when the documents or settings change."),
    tags$ul(
      tags$li("Use Default Stopwords applies the bundled list and common English stopwords. Download Stopwords in Matching lets you review the active list."),
      tags$li("Enter extra stopwords as a comma-separated list, or upload a CSV or XLSX file with a column named word. Remove irrelevant administrative language while retaining useful scientific terms."),
      tags$li("Token types can include unigrams (individual words), bigrams (word pairs), and trigrams (three-word phrases). Unigrams and bigrams are selected by default."),
      tags$li("The request-only model defaults to 3 topics for stopword refinement. The joint model defaults to 4 topics for matching. A warning appears when joint K exceeds the combined number of requests and biosketches."),
      tags$li("Use Top terms per topic and Show top-N contributing topics to control how much explanatory detail is displayed. Click Run again after changing analysis inputs or settings.")
    ),
    tags$details(
      tags$summary("What the Gibbs sampling controls mean"),
      tags$table(class = "table table-striped table-condensed",
        tags$thead(tags$tr(tags$th("Control"), tags$th("Purpose"), tags$th("Default"))),
        tags$tbody(
          control_row("Alpha", "Controls the prior spread of topics within a document; smaller values favor more concentrated topic mixtures.", "0.1"),
          control_row("Delta", "Controls the prior spread of words within a topic; smaller values favor more concentrated word distributions.", "0.1"),
          control_row("Burn-in", "Initial Gibbs sampling iterations before retained sampling.", "2000"),
          control_row("Iterations", "Additional Gibbs sampling iterations.", "3000"),
          control_row("Thin", "Spacing between retained sampling iterations.", "100"),
          control_row("nstart", "Number of model starts. The model keeps the run with the highest likelihood.", "1"),
          control_row("Seed", "Controls randomization. Keep the seed, documents, and settings fixed when comparing repeated runs.", "1234")
        )
      )
    )
      ),
      tags$section(id = "aid-tutorial-results", class = "aid-tutorial-section",
    h3("Read the results"),
    tags$ul(
      tags$li("Final Decision lists candidates for each request in ranked order. Higher cosine similarity means a closer text-based match for the selected method; it is not a probability of a successful collaboration."),
      tags$li("For embedding results, choose a request and ranked collaborator in Request and collaborator descriptions to read the bundled request synopsis and collaborator expertise description."),
      tags$li("In LDA results, lower Jensen-Shannon divergence (JSD) indicates more similar topic distributions. Best Topic and Best Topic Terms help explain a match."),
      tags$li("The match-explanation panel shows topic contributions for a selected request and biosketch. Gamma plots and topic-proportion tables show how each document is distributed across topics."),
      tags$li("Top N controls the automatic candidates displayed. A recognized requested collaborator is shown separately at the top when a matching selected biosketch is available, so that request can have an additional row."),
      tags$li("Review candidates in context, including project needs, expertise, availability, and professional judgment. Rankings reflect the documents and settings used in that analysis.")
    )
      ),
      tags$section(id = "aid-tutorial-collaborators", class = "aid-tutorial-section",
    h3("Explicitly requested collaborators"),
    p("A request can identify a preferred collaborator with a recognizable label, for example:"),
    tags$pre("Requested collaborator: BIOSTATISTICIAN 2"),
    p("When the requested person can be matched to an available selected biosketch, AID scores that profile and places it first with (REQUESTED). Remaining candidates are ranked by the selected matching method. If the corresponding biosketch is unavailable, automatic candidates can still be returned.")
      ),
      tags$section(id = "aid-tutorial-downloads", class = "aid-tutorial-section",
    h3("Download examples and results"),
    p("Open the Reference Documents tab for bundled biosketches and sample request synopses. Analysis results and the active stopword list can be downloaded in Matching."),
    tags$ul(
      tags$li("Download Final Table in Matching exports the current ranking table."),
      tags$li(if (inward)
        "Use Biostatistician biosketches to download the original bundled biosketch files."
        else "Use Biostatistician research interests to download the approved research-interest descriptions available for the numbered aliases."),
      tags$li("Use Sample research requests to download editable synopses for the fictional sample request. The synopsis provides context for the example request."),
      tags$li("Synopses are separate downloads. They are not automatically used for matching; full request files remain the default/example inputs. You can upload a synopsis explicitly if you want to analyze its summarized text.")
    ),
    actionLink("tutorial_open_downloads", "Open Reference Documents", class = "btn btn-default")
      ),
      tags$section(id = "aid-tutorial-help", class = "aid-tutorial-section",
    h3("If something is missing"),
    tags$ul(
      tags$li("If no results appear, confirm that at least one request and one biosketch are selected or uploaded, then click Run."),
      tags$li("If LDA reports no usable biosketch terms, check the NIH section headings and the stopword settings. A general expertise profile may work better with embedding-based matching."),
      tags$li("If an embedding model fails, confirm that the selected model is available through the app's support contact."),
      tags$li("After new bundled files are added, refresh or restart the app session to update the file lists.")
    ),
    actionLink("tutorial_open_contact", "Open Contact", class = "btn btn-default")
      )
      )
    )
  )
}

# Enable the contact form by providing a Web3Forms key for your deployment.
.aid_contact <- function() {
  access_key <- Sys.getenv("AID_WEB3FORMS_KEY", unset = "")
  configured <- nzchar(access_key)
  tags$div(
    style = "max-width: 700px; padding: 12px 0 28px;",
    h2("Contact"),
    p("Send a question or feedback about AID using the form below."),
    if (!configured) {
      p(
        "The contact form is being set up. Sending will be available once setup is complete.",
        role = "status", class = "text-muted"
      )
    },
    tags$form(
      id = "aid-contact-form",
      tags$input(type = "hidden", name = "access_key", value = access_key),
      tags$input(
        type = "checkbox", name = "botcheck",
        style = "display: none;", tabindex = "-1", autocomplete = "off"
      ),
      tags$div(
        class = "form-group",
        tags$label("Your Name", `for` = "aid-contact-name"),
        tags$input(
          id = "aid-contact-name", name = "name", type = "text",
          class = "form-control", autocomplete = "name", required = "required"
        )
      ),
      tags$div(
        class = "form-group",
        tags$label("Your Email", `for` = "aid-contact-email"),
        tags$input(
          id = "aid-contact-email", name = "email", type = "email",
          class = "form-control", autocomplete = "email", required = "required"
        )
      ),
      tags$div(
        class = "form-group",
        tags$label("Subject", `for` = "aid-contact-subject"),
        tags$input(
          id = "aid-contact-subject", name = "subject", type = "text",
          class = "form-control", placeholder = "Question about AID"
        )
      ),
      tags$div(
        class = "form-group",
        tags$label("Message", `for` = "aid-contact-message"),
        tags$textarea(
          id = "aid-contact-message", name = "message", rows = 6,
          class = "form-control", required = "required"
        )
      ),
      tags$button(
        id = "aid-contact-send", type = "submit", class = "btn btn-primary",
        disabled = if (!configured) "disabled" else NULL,
        "Send Message"
      ),
      tags$div(
        id = "aid-contact-status", role = "status", `aria-live` = "polite",
        style = "margin-top: 12px;"
      )
    ),
    tags$script(HTML("
      document.addEventListener('submit', async function(event) {
        if (event.target.id !== 'aid-contact-form') return;
        event.preventDefault();
        const form = event.target;
        const button = document.getElementById('aid-contact-send');
        const status = document.getElementById('aid-contact-status');
        if (button.disabled) return;

        const payload = Object.fromEntries(new FormData(form).entries());
        if (!payload.access_key || payload.botcheck) return;
        payload.name = payload.name.trim();
        payload.email = payload.email.trim();
        payload.message = payload.message.trim();
        if (!payload.name || !payload.email || !payload.message) {
          status.className = 'text-danger';
          status.textContent = 'Please enter your name, email, and message.';
          return;
        }
        payload.subject = 'AID Contact Form: ' +
          (payload.subject.trim() || 'Question or feedback');
        payload.from_name = 'AID App';
        button.disabled = true;
        status.className = 'text-muted';
        status.textContent = 'Sending...';

        try {
          const response = await fetch('https://api.web3forms.com/submit', {
            method: 'POST',
            headers: {
              'Content-Type': 'application/json',
              'Accept': 'application/json'
            },
            body: JSON.stringify(payload)
          });
          const result = await response.json();
          if (response.ok && result.success) {
            status.className = 'text-success';
            status.textContent = 'Your message was sent successfully.';
            form.reset();
          } else {
            status.className = 'text-danger';
            status.textContent = 'Could not send your message. ' +
              (result.message || 'Please try again later.');
          }
        } catch (error) {
          status.className = 'text-danger';
          status.textContent =
            'Could not confirm delivery. Check your connection and try again later.';
        } finally {
          button.disabled = false;
        }
      });
    "))
  )
}

# ============================ UI ============================
ui <- fluidPage(
  tags$head(tags$style(HTML("
    .shiny-plot-output { margin-bottom: 24px; }
    .aid-embedding-context { font-size: 18px; line-height: 1.6; }
    .aid-embedding-context h3 { font-size: 24px; }
    .aid-embedding-context h4 { font-size: 20px; margin-top: 20px; }
    .aid-embedding-context .form-control,
    .aid-embedding-context .selectize-input,
    .aid-embedding-context .selectize-dropdown { font-size: 18px; }
    .aid-description-grid {
      display: grid; grid-template-columns: repeat(2, minmax(0, 1fr));
      gap: 20px; align-items: start; margin: 16px 0 24px;
    }
    .aid-description-panel {
      background: #f7fafc; border: 1px solid #d9e4ec;
      border-top: 4px solid #287d8e; border-radius: 6px;
      padding: 20px 24px; overflow-wrap: anywhere;
    }
    .aid-description-panel h3 { margin-top: 0; color: #253b4a; }
    .aid-description-label { font-weight: 600; color: #36546c; }
    @media (max-width: 1100px) {
      .aid-description-grid { grid-template-columns: 1fr; }
    }

    .control-row .form-group { margin-bottom: 8px; }

    .aid-help-label { position: relative; }
    .aid-help { display: inline-block; margin-left: 5px; font-size: 13px; }
    .aid-help-toggle {
      display: inline-flex; align-items: center; justify-content: center;
      width: 19px; height: 19px; padding: 0; border: 1px solid #687c8d;
      border-radius: 50%; background: #fff; color: #36546c;
      font: 600 12px/1 Arial, sans-serif; cursor: help; vertical-align: middle;
    }
    .aid-help-toggle:focus-visible { outline: 2px solid #337ab7; outline-offset: 2px; }
    .aid-help-text {
      position: absolute; left: 0; top: calc(100% + 8px); z-index: 2000;
      width: min(300px, calc(100vw - 48px)); padding: 11px 13px;
      border-radius: 6px; background: #243746; color: #fff;
      font-size: 13px; font-weight: 400; line-height: 1.5; text-align: left;
      box-shadow: 0 3px 12px rgba(0,0,0,0.2);
      white-space: normal; visibility: hidden; opacity: 0;
    }
    .aid-help:hover .aid-help-text, .aid-help:focus-within .aid-help-text {
      visibility: visible; opacity: 1;
    }
    .aid-help-text::before {
      content: ''; position: absolute; left: 0; right: 0; top: -10px; height: 10px;
    }

  "))),
  titlePanel("AID - AI Assisted Project Delegation System"),
  tabsetPanel(
    id = "aid_tabs", selected = "introduction",

    tabPanel(
      "Introduction", value = "introduction",
      tags$section(
        "aria-label" = "About AID",
        style = "max-width: 900px; padding: 12px 0 28px;",
        h2("About AID"),
        p("AID helps researchers identify potential collaborators by comparing research requests with biosketches and documented expertise. It uses topic modeling and text embeddings to rank candidates based on their research expertise. These recommendations support discussion and collaborator selection; they do not replace professional judgment."),
        h3("Development background"),
        p("AID was developed as an R Shiny application using biostatisticians' biosketches and research requests for statistical collaboration. These documents provided the initial setting for developing and comparing the topic-modeling and embedding-based matching methods."),
        p("The bundled fictional reference documents illustrate that workflow. To explore other collaborator groups, provide biosketches or expertise profiles describing their expertise and research requests describing the collaboration needed."),
        tags$div(
          style = "display: flex; flex-wrap: wrap; gap: 12px; margin-top: 20px;",
          actionLink(
            "introduction_open_tutorial", "Read the Tutorial",
            class = "btn btn-default"
          ),
          actionLink(
            "introduction_open_matching", "Start Matching",
            class = "btn btn-primary"
          )
        )
      )
    ),

    tabPanel("Tutorial", value = "tutorial", .aid_tutorial(inward = FALSE)),
    tabPanel("Matching", value = "matching",
  sidebarLayout(
    sidebarPanel(
      actionButton("run_btn", "Run", class = "btn btn-primary btn-block"),
      tags$hr(),

      h4(.aid_help("Text Engine", "Choose how AID compares research requests with biostatisticians. Embeddings compare meaning; LDA compares learned topic distributions.")),
      selectInput(
        "text_engine",
        .aid_help("Choose matching engine", "Choose Embedding-Based (Semantic) or LDA-Based (Topic), review that method's settings, then click Run."),
        choices = c(
          "Embedding-Based (Semantic)" = "improved_cb",
          "LDA-Based (Topic)" = "lda"
                    ),
        selected = "improved_cb"
      ),

      # Improved CB Analysis controls
      conditionalPanel(
        condition = "input.text_engine == 'improved_cb'",
        tags$div(class = "well",
          tags$h5("Improved CB Analysis Settings"),
          selectInput("improved_embedding_model", .aid_help("Embedding Model:", "Choose the model used to represent document text for similarity matching. Models differ in their supported input length and the information captured by their embeddings."),
                     choices = c(
                       "snowflake-arctic-embed2:latest" = "snowflake-arctic-embed2:latest",
                       "bge-m3:latest" = "bge-m3:latest",
                       "mxbai-embed-large:latest" = "mxbai-embed-large:latest",
                       "nomic-embed-text-v2-moe:latest" = "nomic-embed-text-v2-moe:latest",
                       "nomic-embed-text:latest" = "nomic-embed-text:latest"
                     ),
                     selected = "snowflake-arctic-embed2:latest"),
          tags$p(class = "help-block",
                "This analysis uses uploaded requests and biosketches with advanced embedding similarity.")
        )
      ),

      tags$hr(),

      fileInput("upload_requests", .aid_help("Upload Requests (.pdf, .docx, or .txt)", "Select one or more research requests in a single upload. Include the study aims, data, population, and statistical help needed. A new upload selection replaces the previous upload selection."), accept = c(".pdf", ".docx", ".txt"), multiple = TRUE),
      checkboxInput("use_default_requests", .aid_help("Include example requests", "Include bundled research requests alongside your uploads. Review the selected requests before running the analysis."), value = TRUE),
      uiOutput("default_request_picker"),
      tags$hr(),
      fileInput("biosketch_upload", .aid_help("Upload Biosketches (.pdf, .docx, or .txt)", "Select one or more biosketches. Embeddings use extracted profile text. LDA keeps recognized Personal Statement, Contributions to Science, and Products sections. Files need readable text."), accept = c(".pdf", ".docx", ".txt"), multiple = TRUE),
      checkboxInput("use_default_bios", .aid_help("Include example biosketches", "Include bundled biosketches alongside your uploads. Review the selected profiles before running the analysis."), value = TRUE),
      uiOutput("default_bio_picker"),

      # LDA-specific controls
      conditionalPanel(
        condition = "input.text_engine == 'lda'",
        tags$hr(),
        h4("Stopwords & Tokens"),
        checkboxInput("default_stopwords", .aid_help("Use Default Stopwords (CSV + tidytext)", "Remove common English words and terms in the bundled stopword list before LDA. This affects topic modeling."), value = TRUE),
        fileInput("custom_stopwords", .aid_help("Upload Stopwords (.csv or .xlsx with column 'word')", "Add stopwords from a CSV or Excel file containing a column named word. These terms are removed before LDA."), accept = c(".csv", ".xlsx")),
        textAreaInput("extra_stopwords", .aid_help("Extra Stopwords (comma-separated)", "Enter additional words to exclude from LDA, separated by commas. Click Run after changing the list."), rows = 2),
        checkboxGroupInput("ngram_types", .aid_help("Token types", "Unigrams are individual words, bigrams are two-word phrases, and trigrams are three-word phrases. Selected types become features in the LDA model."), choices = c("Unigrams"=1, "Bigrams"=2, "Trigrams"=3), selected = c(1,2)),
        textOutput("stopword_status"),
        downloadButton("download_stopwords", "Download Stopwords", class = "btn btn-default btn-block"),
        tags$hr(),

        h4("LDA Controls"),
        uiOutput("lda_document_warning"),
        helpText("LDA algorithm: Gibbs sampling"),
        selectInput("top_k", .aid_help("Top N matches", "Maximum number of automatically ranked candidates shown per request. A recognized requested collaborator is placed first in an additional row when available."), choices = 1:5, selected = 3),
        numericInput("k_joint", .aid_help("Number of topics, K", "Sets the number of topics learned jointly from requests and biosketches. The app compares their topic proportions to rank collaborators and explain matches."), min = 2, value = 4, step = 1),
        numericInput("lda_seed",   .aid_help("Seed", "Controls LDA randomization. Keep the seed, documents, and settings fixed when comparing repeated runs."), value = 1234, min = 0, step = 1),
        numericInput("lda_alpha", .aid_help("α (doc→topic prior)", "Alpha controls the prior distribution of topics within each document. Smaller values favor a few dominant topics; larger values favor more evenly distributed topics."), value = 0.1, min = 0, step = 0.001),
          numericInput("lda_delta",  .aid_help("δ (topic→word prior)", "Delta controls the prior distribution of words within each topic. Smaller values favor topics concentrated on fewer words."), value = 0.1, min = 1e-4, step = 0.01),
          numericInput("lda_burnin", .aid_help("burnin", "Number of initial Gibbs sampling iterations before retained sampling begins."), value = 2000, min = 0, step = 100),
          numericInput("lda_iter",   .aid_help("iter", "Number of Gibbs sampling iterations after burn-in. More iterations increase computation time."),   value = 3000, min = 100, step = 100),
          numericInput("lda_thin",   .aid_help("thin", "Spacing between retained Gibbs samples. Larger values retain samples less frequently."),   value = 100, min = 1, step = 1),
        numericInput("lda_nstart", .aid_help("nstart", "Number of independent starts for the topic model. More starts increase computation time."), value = 1, min = 1, step = 1),
        numericInput("k_req",   .aid_help("Number of Topics - Request Only", "Fits a separate model to the requests. Review its top terms for recurring names or generic words that obscure research topics, then add those words to the stopword list and rerun."), min = 2, value = 3, step = 1),
        numericInput("top_terms_n", .aid_help("Top terms per topic (plots/explanations)", "Number of highest-probability terms displayed for each topic. This controls how much topic detail is shown."), min = 3, value = 8, step = 1),
        tags$hr(),


        h4("Plot Sizing"),
        div(class = "control-row",
            numericInput("plot_font_size", .aid_help("Plot font size", "Font size used in the LDA plots. Click Apply Plot Sizing to update the display."), value = 16, min = 8, step = 1),
            numericInput("plot_height_px", .aid_help("Plot height (px)", "Height of each LDA plot in pixels. Click Apply Plot Sizing to update the display."), value = 560, min = 240, step = 20),
            actionButton("apply_plot_btn", "Apply Plot Sizing", class = "btn btn-default btn-block")
        )
      ),

      # LLM-specific controls
      conditionalPanel(
        condition = "input.text_engine == 'improved_cb'",
        tags$hr(),
        h4("LLM Analysis Settings"),
        selectInput("top_k_llm", .aid_help("Top N matches after requested match", "Maximum number of automatic embedding matches shown per request after any available requested collaborator."), choices = 1:10, selected = 3)
      ),

      tags$hr()
    ),
    mainPanel(
      h3(.aid_help("Final Decision", "Ranked candidates for each request. Higher cosine similarity indicates a closer match in this analysis. A recognized requested collaborator appears first and is marked REQUESTED.")),
      DTOutput("final_table"),
      downloadButton("download_final_table", "Download Final Table", class = "btn btn-default"),
      tags$hr(),


      conditionalPanel(
        condition = "input.text_engine == 'improved_cb'",
        tags$div(class = "aid-embedding-context",
          h3(.aid_help(
            "Request and collaborator descriptions",
            "Choose a request and a ranked collaborator to read their bundled descriptions. These descriptions provide context; matching uses the original analysis documents."
          )),
          fluidRow(
            column(6, uiOutput("embedding_request_picker")),
            column(6, uiOutput("embedding_collaborator_picker"))
          ),
          uiOutput("embedding_description_panels")
        ),
        tags$hr()
      ),

      conditionalPanel(
        condition = "input.text_engine == 'lda'",
        h3(.aid_help("Match Explanation (Topic contributions & terms)", "Select a request and biosketch to see which shared topics contribute most to their LDA match.")),
        uiOutput("pair_picker"),
        numericInput("top_explain_topics", .aid_help("Show top-N contributing topics", "Number of shared topics shown in the explanation. Contributions are calculated from the request and biosketch topic proportions."), min = 1, value = 3, step = 1),
        DTOutput("explain_table"),
        tags$hr()
      ),

      conditionalPanel(
        condition = "input.text_engine == 'lda'",
        h3(.aid_help("Joint LDA (Requests + Biosketches)", "Fits topics using the selected requests and biosketches together. These topic distributions provide the LDA rankings.")),
        h4(.aid_help("Top Terms (Joint)", "Highest-probability terms in each topic learned from the combined requests and biosketches.")), uiOutput("joint_top_terms_ui"),
        h4(.aid_help("Gamma (Joint)", "Shows each document's proportions across the joint LDA topics.")),     uiOutput("joint_gamma_ui"),
        h4(.aid_help("Select documents to inspect topic vectors", "Choose which document topic proportions to display in the table below.")),
        uiOutput("joint_doc_picker"),
        DTOutput("joint_theta_table"),
        tags$hr(),

        h3(.aid_help("Requests-only LDA (for stopword refinement)", "Fits a separate model using only requests to help identify irrelevant words and refine stopwords. Final LDA rankings use the joint model.")),
        h4(.aid_help("Top Terms (Requests)", "Highest-probability terms in each topic learned from the requests-only model.")), uiOutput("req_top_terms_ui"),
        h4(.aid_help("Gamma (Requests)", "Shows each request's proportions across the requests-only topics.")),     uiOutput("req_gamma_ui"),
        h4(.aid_help("Topic Proportions (select requests)", "Choose requests to display their topic proportions in the diagnostic table.")),
        uiOutput("req_doc_picker"),
        DTOutput("req_theta_table"),

        tags$hr()
      ),



    )
  )
    ),


    tabPanel(
      "Reference Documents", value = "downloads",
      tags$div(
        style = "max-width: 1050px; padding: 12px 0 28px;",
        h2("Reference Documents"),
        fluidRow(
          column(
            6,
            tags$div(
              class = "well",
              h3(.aid_help(
                "Biostatistician research interests",
                "Choose a biostatistician to download an available research-interest description."
              )),
              p("Select a biostatistician to download a brief research-interest description."),
              uiOutput("research_interest_download_ui")
            )
          ),
          column(
            6,
            tags$div(
              class = "well",
              h3(.aid_help(
                "Sample research requests",
                "Download the editable synopsis for the fictional sample request."
              )),
              p("Select a sample request to download a synopsis of the project and statistical support requested."),
              uiOutput("request_synopsis_download_ui")
            )
          )
        )
      )
    ),

    tabPanel("Contact", value = "contact", .aid_contact())
  ),
  tags$footer(
    style = "margin-top: 32px; padding: 16px 0; border-top: 1px solid #ddd; text-align: center;",
    "Created by the ",
    tags$a(
      "Cancer Biostatistics Shared Resource",
      href = "https://uofuhealth.utah.edu/huntsman/shared-resources/cancer-biostatistics",
      target = "_blank",
      rel = "noopener noreferrer"
    ),
    ", Huntsman Cancer Institute, University of Utah."
  )
)

# ============================ SERVER ============================
server <- function(input, output, session) {

  observeEvent(input$introduction_open_tutorial, {
    updateTabsetPanel(session, "aid_tabs", selected = "tutorial")
  }, ignoreInit = TRUE)
  observeEvent(input$introduction_open_matching, {
    updateTabsetPanel(session, "aid_tabs", selected = "matching")
  }, ignoreInit = TRUE)

  observeEvent(input$tutorial_open_matching, {
    updateTabsetPanel(session, "aid_tabs", selected = "matching")
  }, ignoreInit = TRUE)

  observeEvent(input$tutorial_open_downloads, {
    updateTabsetPanel(session, "aid_tabs", selected = "downloads")
  }, ignoreInit = TRUE)

  observeEvent(input$tutorial_open_contact, {
    updateTabsetPanel(session, "aid_tabs", selected = "contact")
  }, ignoreInit = TRUE)

  # ---- Reactive plot config ----
  plot_cfg <- reactiveValues(font = 16, height = 560)
  observeEvent(input$apply_plot_btn, {
    plot_cfg$font   <- as.numeric(input$plot_font_size %||% 16)
    plot_cfg$height <- as.numeric(input$plot_height_px %||% 560)
  }, ignoreInit = FALSE)
  plot_height_px <- reactive({ paste0(plot_cfg$height, "px") })

  # ---- LDA control ----
  lda_control <- reactive({
    whole <- function(value, default, minimum, label) {
      value <- value %||% default
      validate(need(length(value) == 1 && is.finite(value) && value >= minimum &&
                      value == floor(value), paste(label, "must be a whole number of at least", minimum)))
      as.integer(value)
    }
    positive <- function(value, default, label) {
      value <- value %||% default
      validate(need(length(value) == 1 && is.finite(value) && value > 0,
                    paste(label, "must be greater than zero.")))
      value
    }
    ns <- whole(input$lda_nstart, 1, 1, "Number of starts")
    base_seed <- whole(input$lda_seed, 1234, 0, "Seed")
    seed_ctrl <- if (ns > 1) as.list(base_seed + seq_len(ns) - 1L) else base_seed
    list(alpha = positive(input$lda_alpha, .1, "Alpha"),
         delta = positive(input$lda_delta, .1, "Delta"),
         burnin = whole(input$lda_burnin, 2000, 0, "Burn-in"),
         iter = whole(input$lda_iter, 3000, 1, "Iterations"),
         thin = whole(input$lda_thin, 100, 1, "Thinning interval"),
         nstart = ns, best = TRUE, seed = seed_ctrl, verbose = 0)
  })

  # ---- Requests ----
  .read_request_files <- function(paths_named_vec) {
    if (length(paths_named_vec) == 0) {
      return(tibble::tibble(id = character(), text = character(), path = character()))
    }
    source_names <- names(paths_named_vec)
    if (is.null(source_names)) source_names <- basename(paths_named_vec)
    texts <- lapply(paths_named_vec, function(f) {
      ext <- tolower(tools::file_ext(f))
      if (ext == "pdf") {
        paste(pdftools::pdf_text(f), collapse = "\n")
      } else if (ext == "docx") {
        read_docx_to_text(f)
      } else if (ext == "txt") {
        read_txt_to_text(f)
      } else {
        ""
      }
    })
    tibble::tibble(
      id = .make_unique_ids(basename(source_names)),
      text = unlist(texts, use.names = FALSE),
      path = unname(paths_named_vec)
    )
  }

  default_request_files <- reactive({
    if (!isTRUE(input$use_default_requests)) return(character(0))
    dir_path <- "default_requests"
    if (!dir.exists(dir_path)) return(character(0))
    files <- list.files(dir_path, pattern = "\\.(pdf|docx|txt)$", full.names = TRUE, ignore.case = TRUE)
    files <- .sort_sample_requests(files)
    names(files) <- basename(files)
    files
  })

  default_request_index <- reactive({
    files <- default_request_files()
    if (length(files) == 0) return(tibble::tibble(id = character(), path = character()))
    tibble::tibble(id = basename(files), path = unname(files))
  })

  output$default_request_picker <- renderUI({
    if (!isTRUE(input$use_default_requests)) return(NULL)
    idx <- default_request_index()
    if (nrow(idx) == 0) {
      return(helpText("No example request files were found."))
    }
    checkboxGroupInput(
      "default_request_selected", .aid_help("Select example requests:", "Choose the bundled research requests to include in the comparison. Click Run after changing the selection."),
      choices = setNames(idx$id, idx$id), selected = intersect("sample_request_5.txt", idx$id)
    )
  })

  req_texts <- reactive({
    input$run_btn # Reread selected files on every run.
    default_tbl <- tibble::tibble(id = character(), text = character(), path = character())
    if (isTRUE(input$use_default_requests)) {
      idx <- default_request_index()
      sel <- intersect(input$default_request_selected %||% character(0), idx$id)
      if (length(sel) > 0) {
        files_to_read <- idx$path[match(sel, idx$id)]
        names(files_to_read) <- basename(files_to_read)
        default_tbl <- .read_request_files(files_to_read)
      }
    }

    upload_tbl <- tibble::tibble(id = character(), text = character(), path = character())
    if (!is.null(input$upload_requests)) {
      upload_files <- input$upload_requests$datapath
      names(upload_files) <- input$upload_requests$name
      upload_tbl <- .read_request_files(upload_files)
    }

    dplyr::bind_rows(dplyr::mutate(default_tbl, .bundled = TRUE),
                     dplyr::mutate(upload_tbl, .bundled = FALSE)) |>
      dplyr::distinct(id, .keep_all = TRUE) |>
      dplyr::filter(nzchar(text)) |>
      dplyr::select(id, text, .bundled)
  })

  # ---- Default biosketch folder "./biosketch" ----
  default_bio_files <- reactive({
    if (!isTRUE(input$use_default_bios)) return(character(0))
    dir_path <- "biosketch"
    if (!dir.exists(dir_path)) return(character(0))
    files <- list.files(dir_path, pattern = "\\.(pdf|docx|txt)$", full.names = TRUE, ignore.case = TRUE)
    names(files) <- basename(files)
    files
  })

  default_bio_index <- reactive({
    files <- default_bio_files()
    if (length(files) == 0) return(tibble::tibble(id = character(), biostatistician = character(), path = character()))
    df <- .read_biosketch_files(files)
    df |>
      dplyr::distinct(id, path, .keep_all = TRUE) |>
      dplyr::arrange(match(id, .sort_public_bios(id)))
  })

  output$default_bio_picker <- renderUI({
    if (!isTRUE(input$use_default_bios)) return(NULL)
    idx <- default_bio_index()
    if (nrow(idx) == 0) {
      return(helpText("No example biosketches were found."))
    }
    updated <- grepl(" (UPDATED BIOSKETCH)", idx$id, fixed = TRUE)
    collaborator <- sub(" (UPDATED BIOSKETCH)", "", idx$id, fixed = TRUE)
    selected <- idx$id[updated | !collaborator %in% collaborator[updated]]
    checkboxGroupInput("default_bio_selected", .aid_help("Select example biostatisticians:", "Biosketches marked Updated Biosketch are newer versions. Entries without that label are the original versions."),
                       choices = setNames(idx$id, idx$id), selected = selected)
  })

  # ---- Public research-interest downloads ----
  research_interest_index <- reactive({
    dir_path <- "research_interests"
    if (!dir.exists(dir_path)) {
      return(tibble::tibble(alias = character(), path = character(), filename = character()))
    }
    files <- list.files(
      dir_path,
      pattern = "\\.(pdf|docx|txt|md)$",
      full.names = TRUE,
      ignore.case = TRUE
    )
    if (length(files) == 0) {
      return(tibble::tibble(alias = character(), path = character(), filename = character()))
    }
    stems <- tools::file_path_sans_ext(basename(files))
    numbers <- stringr::str_match(
      tolower(stems),
      "^biostatistician[ _-]*([0-9]+)"
    )[, 2]
    keep <- !is.na(numbers) & as.integer(numbers) >= 1L &
      as.integer(numbers) %in% as.integer(stringr::str_extract(unname(.public_biostatistician_aliases), "[0-9]+"))
    tibble::tibble(
      alias = paste("BIOSTATISTICIAN", as.integer(numbers[keep])),
      path = files[keep],
      filename = basename(files[keep])
    ) |>
      dplyr::arrange(as.integer(stringr::str_extract(alias, "[0-9]+"))) |>
      dplyr::distinct(alias, .keep_all = TRUE)
  })

  output$research_interest_download_ui <- renderUI({
    idx <- research_interest_index()
    if (nrow(idx) == 0) {
      return(helpText(
        'Research-interest descriptions will be available here once files are added to "./research_interests".'
      ))
    }
    tagList(
      selectInput(
        "research_interest_selected", .aid_help("Biostatistician:", "Choose an available biostatistician to download a research-interest description."),
        choices = setNames(idx$alias, idx$alias), selected = idx$alias[[1]]
      ),
      downloadButton("download_research_interest", "Download Description")
    )
  })

  output$download_research_interest <- downloadHandler(
    filename = function() {
      idx <- research_interest_index()
      selected <- input$research_interest_selected %||% ""
      match_row <- idx[idx$alias == selected, , drop = FALSE]
      if (nrow(match_row) == 0) "research_interests.txt" else match_row$filename[[1]]
    },
    content = function(file) {
      idx <- research_interest_index()
      selected <- input$research_interest_selected %||% ""
      match_row <- idx[idx$alias == selected, , drop = FALSE]
      validate(need(nrow(match_row) == 1, "The selected description is unavailable."))
      copied <- file.copy(match_row$path[[1]], file, overwrite = TRUE)
      validate(need(isTRUE(copied), "The selected description could not be downloaded."))
    }
  )

  # ---- Sample request synopsis downloads ----
  request_synopsis_index <- reactive({
    empty <- tibble::tibble(number = integer(), id = character(), path = character(), filename = character())
    dir_path <- "request_synopses"
    if (!dir.exists(dir_path)) return(empty)
    files <- list.files(dir_path,
      pattern = "^sample_request_[0-9]+_synopsis\\.(pdf|docx|txt)$",
      full.names = TRUE, ignore.case = TRUE)
    if (!length(files)) return(empty)
    numbers <- as.integer(stringr::str_match(basename(files),
      stringr::regex("^sample_request_([0-9]+)_synopsis", ignore_case = TRUE))[, 2])
    tibble::tibble(number = numbers, id = as.character(numbers), path = files, filename = basename(files)) |>
      dplyr::arrange(number, filename) |>
      dplyr::distinct(number, .keep_all = TRUE)
  })

  output$request_synopsis_download_ui <- renderUI({
    idx <- request_synopsis_index()
    if (!nrow(idx)) return(helpText("Sample request synopses are not available yet."))
    tagList(
      selectInput("request_synopsis_selected", .aid_help("Sample request:", "Choose an example to download its editable synopsis. Downloading a synopsis does not add it to the analysis."),
        choices = setNames(idx$id, paste("Sample request", idx$number)), selected = idx$id[[1]]),
      downloadButton("download_request_synopsis", "Download Synopsis")
    )
  })

  output$download_request_synopsis <- downloadHandler(
    filename = function() {
      idx <- request_synopsis_index()
      selected <- input$request_synopsis_selected %||% ""
      row <- idx[idx$id == selected, , drop = FALSE]
      if (!nrow(row)) "request_synopsis.docx" else row$filename[[1]]
    },
    content = function(file) {
      idx <- request_synopsis_index()
      selected <- input$request_synopsis_selected %||% ""
      row <- idx[idx$id == selected, , drop = FALSE]
      validate(need(nrow(row) == 1, "The selected synopsis is unavailable."))
      copied <- file.copy(row$path[[1]], file, overwrite = TRUE)
      validate(need(isTRUE(copied), "The selected synopsis could not be downloaded."))
    }
  )

  # ---- Biosketch texts ----
  bios_texts_upload <- reactive({
    if (is.null(input$biosketch_upload)) return(tibble::tibble(id = character(), biostatistician = character(), text = character(), path = character()))
    files <- input$biosketch_upload$datapath
    names(files) <- input$biosketch_upload$name
    .read_biosketch_files(files)
  })

  bios_texts_combined <- reactive({
    input$run_btn # Reread selected files on every run.
    default_tbl <- tibble::tibble(
      id = character(), biostatistician = character(), text = character(),
      path = character(), filename = character()
    )
    if (isTRUE(input$use_default_bios)) {
      idx <- default_bio_index()
      sel <- intersect(input$default_bio_selected %||% character(0), idx$id)
      if (length(sel) > 0) {
        files_to_read <- idx$path[match(sel, idx$id)]
        names(files_to_read) <- basename(files_to_read)
        default_tbl <- .read_biosketch_files(files_to_read)
      }
    }
    uploads_tbl <- bios_texts_upload()
    dplyr::bind_rows(dplyr::mutate(default_tbl, .bundled = TRUE),
                     dplyr::mutate(uploads_tbl, .bundled = FALSE)) |>
      dplyr::filter(nzchar(text)) |>
      dplyr::mutate(.filename_key = tolower(basename(filename))) |>
      dplyr::distinct(.filename_key, .keep_all = TRUE) |>
      dplyr::mutate(id = .make_unique_ids(biostatistician)) |>
      dplyr::select(-.filename_key)
  })

  # ---- Stopwords ----
  custom_stopwords <- reactive({
    if (is.null(input$custom_stopwords)) return(tibble(word = character(0)))
    ext <- tools::file_ext(input$custom_stopwords$name)
    df <- switch(ext,
                 "csv"  = read.csv(input$custom_stopwords$datapath, stringsAsFactors = FALSE),
                 "xlsx" = readxl::read_excel(input$custom_stopwords$datapath),
                 stop("Unsupported file type"))
    names(df) <- tolower(str_trim(names(df)))
    validate(need("word" %in% names(df), "Stopword file must have a 'word' column."))
    df |> select(word) |> mutate(word = tolower(str_trim(word)))
  })

  typed_stopwords <- reactive({
    if (input$extra_stopwords == "") return(tibble(word = character(0)))
    tibble(word = str_split(input$extra_stopwords, ",\\s*")[[1]]) |> mutate(word = tolower(str_trim(word)))
  })

  all_stopwords <- reactive({
    if (input$default_stopwords) {
      bind_rows(stop_words, default_stopwords, custom_stopwords(), typed_stopwords()) |>
        mutate(word = tolower(trimws(word))) |> distinct(word) |> filter(!is.na(word), word != "")
    } else {
      bind_rows(custom_stopwords(), typed_stopwords()) |>
        mutate(word = tolower(trimws(word))) |> distinct(word) |> filter(!is.na(word), word != "")
    }
  })

  output$stopword_status <- renderText({ paste("Total stopwords in use:", nrow(all_stopwords())) })

  ngram_spec <- reactive({
    if (is.null(input$ngram_types) || length(input$ngram_types) == 0) return(1L)
    sort(as.integer(input$ngram_types))
  })

  output$lda_document_warning <- renderUI({
    total_count <- nrow(req_texts()) + nrow(bios_texts_combined())
    k <- input$k_joint
    if (length(k) != 1L || !is.finite(k) || k <= total_count) return(NULL)
    tags$div(class = "alert alert-warning", role = "alert",
      tags$strong("Warning: Number of topics exceeds the number of documents. This may impact the quality of the matches."),
      tags$p(sprintf("Requests + biosketches: %s topics, %s selected documents.", k, total_count)),
      tags$small("Counts include bundled selections and uploads."))
  })

  # ================= Requests-only LDA =================
  req_lda <- eventReactive(input$run_btn, {
    req(input$text_engine == "lda")
    req(req_texts())
    withProgress(message = "Running requests-only LDA", value = 0, {
      incProgress(0.1, detail = "Preparing request text...")
      tok <- get_request_tokens(req_texts(), custom_stopwords = all_stopwords(), ngrams = ngram_spec())
      incProgress(0.2, detail = "Building the document-term matrix...")
      dtm <- tok |> count(id, word) |> cast_dtm(id, word, n)
      incProgress(0.15, detail = "Fitting the Gibbs model and preparing topic summaries...")
      fit <- run_lda_full(dtm, k = input$k_req, control = lda_control(),
                         seed = input$lda_seed, top_n = input$top_terms_n)
      incProgress(0.55, detail = "Requests-only LDA complete.")
      fit
    })
  }, ignoreInit = TRUE)

  output$req_top_terms_plot <- renderPlot({
    req(req_lda())
    req_lda()$top_terms_plot + theme(text = element_text(size = plot_cfg$font))
  })
  output$req_gamma_plot <- renderPlot({
    req(req_lda())
    req_lda()$gamma_plot + theme(text = element_text(size = plot_cfg$font))
  })

  output$req_top_terms_ui <- renderUI({
    req(plot_cfg$height)
    plotOutput("req_top_terms_plot", height = plot_height_px())
  })
  output$req_gamma_ui <- renderUI({
    req(plot_cfg$height)
    plotOutput("req_gamma_plot", height = plot_height_px())
  })

  output$req_doc_picker <- renderUI({
    req(req_lda())
    docs <- rownames(req_lda()$doc_topic)
    selectizeInput("req_docs_view", "Choose requests to view topics:", choices = docs, selected = docs, multiple = TRUE)
  })

  output$req_theta_table <- renderDT({
    req(req_lda())
    theta <- req_lda()$doc_topic
    if (!is.null(input$req_docs_view)) theta <- theta[rownames(theta) %in% input$req_docs_view, , drop = FALSE]
    tbl <- as.data.frame(theta) |> tibble::rownames_to_column("document") |>
      dplyr::mutate(dplyr::across(where(is.numeric), ~ round(.x, 4)))
    datatable(tbl, options = list(pageLength = 10, autoWidth = TRUE))
  })

  # ================= Joint LDA (Requests + Bios) =================
  joint_fit <- eventReactive(input$run_btn, {
    req(input$text_engine == "lda")
    req(req_texts(), bios_texts_combined())
    withProgress(message = "Running LDA for requests and biosketches", value = 0, {
      incProgress(0.1, detail = "Preparing request text...")
      req_tok <- get_request_tokens(req_texts(), custom_stopwords = all_stopwords(), ngrams = ngram_spec())
      incProgress(0.1, detail = "Preparing biosketch text...")
      bios_tok <- clean_biosketch_tokens(bios_texts_combined(), custom_stopwords = all_stopwords(), ngrams = ngram_spec())
      validate(need(nrow(req_tok) > 0, "No request terms remain. Check request content and stopwords."))
      validate(need(nrow(bios_tok) > 0,
        "No biosketch terms remain. Check the Personal Statement, Contributions to Science, or Products sections and stopwords."))
      incProgress(0.15, detail = "Building the combined document-term matrix...")
      all_tok <- bind_rows(req_tok |> mutate(src = "REQUEST") |> select(id, word),
                           bios_tok |> mutate(src = "BIOSKETCH") |> select(id, word))
      dtm <- all_tok |> count(id, word) |> cast_dtm(id, word, n)
      incProgress(0.1, detail = "Fitting the Gibbs model and preparing topic summaries...")
      fit <- run_lda_full(dtm, k = input$k_joint, control = lda_control(),
                          seed = input$lda_seed, top_n = input$top_terms_n)
      incProgress(0.45, detail = "Preparing document topic proportions...")
      docs <- rownames(fit$doc_topic)
      req_ids <- intersect(docs, req_texts()$id)
      bio_ids <- setdiff(docs, req_ids)
      result <- list(
        fit = fit,
        req_theta = fit$doc_topic[req_ids, , drop = FALSE],
        bio_theta = fit$doc_topic[bio_ids, , drop = FALSE]
      )
      incProgress(0.1, detail = "Joint LDA complete.")
      result
    })
  }, ignoreInit = TRUE)

  output$joint_top_terms_plot <- renderPlot({
    req(joint_fit())
    joint_fit()$fit$top_terms_plot + theme(text = element_text(size = plot_cfg$font))
  })
  output$joint_gamma_plot <- renderPlot({
    req(joint_fit())
    joint_fit()$fit$gamma_plot + theme(text = element_text(size = plot_cfg$font))
  })

  output$joint_top_terms_ui <- renderUI({
    req(plot_cfg$height)
    plotOutput("joint_top_terms_plot", height = plot_height_px())
  })
  output$joint_gamma_ui <- renderUI({
    req(plot_cfg$height)
    plotOutput("joint_gamma_plot", height = plot_height_px())
  })

  output$joint_doc_picker <- renderUI({
    req(joint_fit())
    req_choices <- rownames(joint_fit()$req_theta)
    bio_choices <- .sort_public_bios(rownames(joint_fit()$bio_theta))
    tagList(
      selectizeInput("joint_req_sel", "Requests:", choices = req_choices, selected = req_choices, multiple = TRUE),
      selectizeInput("joint_bio_sel", "Biosketches:", choices = bio_choices, selected = bio_choices, multiple = TRUE)
    )
  })

  output$joint_theta_table <- renderDT({
    req(joint_fit())
    req_theta <- joint_fit()$req_theta
    bio_theta <- joint_fit()$bio_theta
    if (!is.null(input$joint_req_sel)) req_theta <- req_theta[rownames(req_theta) %in% input$joint_req_sel, , drop = FALSE]
    if (!is.null(input$joint_bio_sel)) bio_theta <- bio_theta[rownames(bio_theta) %in% input$joint_bio_sel, , drop = FALSE]
    bio_theta <- bio_theta[.public_bio_order(rownames(bio_theta)), , drop = FALSE]
    tbl <- dplyr::bind_rows(
      as.data.frame(req_theta) |> tibble::rownames_to_column("document") |> dplyr::mutate(source = "REQUEST"),
      as.data.frame(bio_theta) |> tibble::rownames_to_column("document") |> dplyr::mutate(source = "BIOSKETCH")
    ) |>
      dplyr::relocate(source, document) |>
      dplyr::mutate(dplyr::across(where(is.numeric), ~ round(.x, 4)))
    datatable(tbl, options = list(pageLength = 10, autoWidth = TRUE))
  })

  # ---- Similarities (cosine & JSD) ----
  sim_results <- reactive({
    req(joint_fit())
    R <- joint_fit()$req_theta; B <- joint_fit()$bio_theta
    if (nrow(R) == 0 || nrow(B) == 0) return(tibble(request = character(), biosketch = character(), cosine = numeric(), jsd = numeric()))
    cos <- text2vec::sim2(R, B, method = "cosine", norm = "l2")
    jsd <- pairwise_jsd(R, B)
    cos_df <- as.data.frame(cos) |> tibble::rownames_to_column("request") |>
      pivot_longer(-request, names_to = "biosketch", values_to = "cosine")
    jsd_df <- as.data.frame(jsd) |> tibble::rownames_to_column("request") |>
      pivot_longer(-request, names_to = "biosketch", values_to = "jsd")
    left_join(cos_df, jsd_df, by = c("request","biosketch")) |>
      mutate(cosine = as.numeric(cosine), jsd = as.numeric(jsd))
  })

  # ---- Explanation picker ----
  output$pair_picker <- renderUI({
    req(input$text_engine == "lda")
    sr <- sim_results()
    if (nrow(sr) == 0) return(helpText("No request–biosketch pairs to explain yet."))
    best <- sr |>
      group_by(request) |>
      arrange(desc(cosine), jsd) |>
      slice(1) |>
      ungroup()
    sel_req <- best$request[1]; sel_bio <- best$biosketch[1]
    bio_choices <- .sort_public_bios(unique(sr$biosketch))
    tagList(
      fluidRow(
        column(6, selectizeInput("exp_req", "Request:", choices = unique(sr$request), selected = sel_req)),
        column(6, selectizeInput("exp_bio", "Biosketch:", choices = bio_choices, selected = sel_bio))
      )
    )
  })

  output$explain_table <- renderDT({
    req(input$text_engine == "lda")
    req(joint_fit(), input$exp_req, input$exp_bio)
    validate(need(length(input$top_explain_topics) == 1 && is.finite(input$top_explain_topics) &&
                    input$top_explain_topics >= 1 && input$top_explain_topics == floor(input$top_explain_topics),
                  "Enter a positive whole number of contributing topics."))
    RF <- joint_fit()$req_theta
    BF <- joint_fit()$bio_theta
    validate(need(input$exp_req %in% rownames(RF) && input$exp_bio %in% rownames(BF),
                  "Selected pair not available in topic matrix"))
    theta_r <- RF[input$exp_req, , drop = TRUE]
    theta_b <- BF[input$exp_bio, , drop = TRUE]
    prod_w  <- theta_r * theta_b
    df <- tibble(topic = seq_along(theta_r),
                 theta_request = theta_r,
                 theta_biosketch = theta_b,
                 contribution = prod_w) |>
      arrange(desc(contribution)) |>
      slice_head(n = input$top_explain_topics)
    top_terms <- joint_fit()$fit$topic_top_terms
    df <- df |>
      left_join(top_terms, by = "topic") |>
      mutate(across(c(theta_request, theta_biosketch, contribution), ~ round(.x, 4))) |>
      rename(`top_terms (joint LDA)` = top_terms)
    datatable(df, options = list(pageLength = input$top_explain_topics, autoWidth = TRUE))
  })

  best_topic_idx <- function(r, b, RF, BF) {
    if (!(r %in% rownames(RF)) || !(b %in% rownames(BF))) return(NA_integer_)
    which.max(RF[r, ] * BF[b, ])
  }
  best_topic_contrib <- function(r, b, RF, BF) {
    if (!(r %in% rownames(RF)) || !(b %in% rownames(BF))) return(NA_real_)
    prod <- RF[r, ] * BF[b, ]
    prod[which.max(prod)]
  }

  # ================= Improved CB Analysis =================
  session_embeddings <- new.env(parent = emptyenv())
  improved_cb_results <- eventReactive(input$run_btn, {
    req(input$text_engine == "improved_cb")
    req_tbl <- req_texts()
    bio_tbl <- bios_texts_combined()

    validate(need(nrow(req_tbl) > 0, "Upload requests first."))
    validate(need(nrow(bio_tbl) > 0, "Load biosketches first."))

    withProgress(message = 'Running Improved CB Analysis...', value = 0, {
      incProgress(0.1, detail = "Processing requests and biosketches...")

      results <- analyze_improved_cb_requests_shiny(
        req_texts_df = req_tbl,
        bios_texts_df = bio_tbl,
        model = input$improved_embedding_model,
        embedding_cache = list(
          model_digest = embedding_model_digest(input$improved_embedding_model),
          directory = Sys.getenv("AID_EMBEDDING_CACHE_DIR",
                                  unset = tools::R_user_dir("AID", "cache")),
          session = session_embeddings
        )
      )

      incProgress(1, detail = "Analysis complete!")

      if ("error" %in% names(results)) {
        validate(need(FALSE, results$error))
      }

      results
    })
  }, ignoreInit = TRUE)

  # ---- Final Decision Data (Top-N) with LDA/LLM/Improved CB switch ----
  final_table_data <- reactive({

    # --------- IMPROVED CB MODE ----------
    if ((input$text_engine %||% "lda") == "improved_cb") {
      results <- improved_cb_results()
      if ("error" %in% names(results)) {
        return(tibble(
          Rank = 1L,
          Request = "ERROR",
          Biostatistician = "",
          Cosine = NA_real_
        ))
      }

      # Convert the similarity results to the expected format
      cos_df <- results$full_similarity_matrix
      bio_meta <- results$biosketches |>
        dplyr::distinct(id, .keep_all = TRUE) |>
        dplyr::transmute(
          Biosketch = id,
          MatchedBiostatistician = biostatistician,
          collaborator_key = .collaborator_key(biostatistician)
        )

      if (nrow(cos_df) == 0) {
        return(tibble(
          Rank = 1L,
          Request = "No results",
          Biostatistician = "",
          Cosine = NA_real_
        ))
      }

      # Get requested biostatisticians (if extractable from uploaded requests)
      req_tbl <- req_texts()
      requested_tbl <- tryCatch({
        get_biostatistician(req_tbl, num_authors = 2) |>
          transmute(
            Request = id,
            requested_bio = toupper(trimws(biostatistician)),
            requested_key = .collaborator_key(biostatistician)
          ) |>
          filter(!is.na(requested_bio), requested_bio != "", requested_bio != "NONE")
      }, error = function(e) {
        tibble(Request = character(), requested_bio = character(), requested_key = character())
      })

      # Include requested biostatistician first (if present), then next N best cosine matches
      top_n_llm <- suppressWarnings(as.integer(input$top_k_llm %||% 3))
      if (is.na(top_n_llm) || top_n_llm < 1) top_n_llm <- 3L

      # Ensure all values are numeric
      cos_df <- cos_df |>
        mutate(
          Request = as.character(Request),
          Biosketch = as.character(Biosketch),
          Cosine = as.numeric(Cosine)
        ) |>
        left_join(bio_meta, by = "Biosketch")

      # Get all unique requests
      all_requests <- unique(cos_df$Request)
      out_list <- list()

      for (req_id in all_requests) {
        # Get all matches for this request, sorted by cosine (descending)
        matches <- cos_df |>
          filter(Request == req_id) |>
          arrange(desc(Cosine))

        # Check if there's a requested biostatistician for this request
        requested_key <- requested_tbl |>
          filter(Request == req_id) |>
          dplyr::pull(requested_key)
        requested_key <- if (length(requested_key) == 0) NA_character_ else first(requested_key)

        result_df <- tibble()

        # If there's a requested biostatistician, list matching biosketch files first.
        if (!is.na(requested_key) && nzchar(requested_key)) {
          result_df <- matches |>
            filter(collaborator_key == requested_key) |>
            slice_head(n = 1) |>
            mutate(
              Rank = row_number(),
              Biostatistician = MatchedBiostatistician,
              requested_row = TRUE,
              Cosine = round(Cosine, 4)
            ) |>
            select(Rank, Request, Biostatistician, Biosketch, requested_row, Cosine)
        }

        # Add top N cosine matches after any requested biostatistician files.
        excluded_biosketches <- if ("Biosketch" %in% names(result_df)) {
          result_df$Biosketch
        } else {
          character(0)
        }
        top_matches <- matches |>
          filter(is.na(requested_key) | collaborator_key != requested_key) |>
          filter(!(Biosketch %in% excluded_biosketches)) |>
          slice_head(n = top_n_llm) |>
          mutate(
            Biostatistician = MatchedBiostatistician,
            requested_row = FALSE,
            Rank = if (nrow(result_df) > 0) row_number() + 1L else row_number(),
            Cosine = round(Cosine, 4)
          ) |>
          select(Rank, Request, Biostatistician, Biosketch, requested_row, Cosine)

        # Combine requested + top matches
        result_df <- bind_rows(result_df, top_matches)
        out_list[[req_id]] <- result_df
      }

      out <- bind_rows(out_list) |>
        mutate(
          Biostatistician = Biosketch,
          Biostatistician = if_else(requested_row, paste0(Biostatistician, " (REQUESTED)"), Biostatistician)
        ) |>
        select(Rank, Request, Biostatistician, Cosine) |>
        arrange(Request, Rank)

      return(out)
    }



    # --------- LDA MODE (original) ----------
    req(sim_results(), joint_fit(), req_texts())
    bio_meta <- bios_texts_combined() |>
      dplyr::distinct(id, .keep_all = TRUE) |>
      dplyr::transmute(
        biosketch = id,
        biostatistician = biostatistician,
        collaborator_key = .collaborator_key(biostatistician)
      )
    sr <- sim_results() |>
      left_join(bio_meta, by = "biosketch")
    if (nrow(sr) == 0) {
      return(tibble(
        Rank = 1L,
        Request = "No LDA matches",
        Biostatistician = "",
        Cosine = NA_real_,
        JSD = NA_real_,
        `Best Topic` = NA_integer_,
        `Best Topic Contribution` = NA_real_,
        `Best Topic Terms` = "Check uploaded files and click Run"
      ))
    }

    ranked <- sr |>
      group_by(request) |>
      arrange(desc(cosine), jsd) |>
      mutate(Rank = row_number()) |>
      ungroup()

    requested_tbl <- tryCatch({
      get_biostatistician(req_texts(), num_authors = 2) |>
        transmute(
          request = id,
          requested = toupper(trimws(biostatistician)),
          requested_key = .collaborator_key(biostatistician)
        ) |>
        filter(!is.na(requested), requested != "", requested != "NONE")
    }, error = function(e) {
      tibble(request = character(), requested = character(), requested_key = character())
    })

    RF <- joint_fit()$req_theta
    BF <- joint_fit()$bio_theta
    terms_map <- joint_fit()$fit$topic_top_terms

    req_rows <- if (nrow(requested_tbl) > 0) {
      req_scores <- requested_tbl |>
        left_join(sr, by = c("request" = "request", "requested_key" = "collaborator_key")) |>
        filter(!is.na(biosketch)) |>
        group_by(request) |>
        slice_max(order_by = cosine, n = 1, with_ties = FALSE) |>
        ungroup() |>
        transmute(
          request,
          requested,
          biostatistician,
          biosketch,
          cosine = as.numeric(cosine),
          jsd = as.numeric(jsd)
        )
      tibble(
        request = req_scores$request,
        requested = req_scores$requested,
        biostatistician = req_scores$biostatistician,
        biosketch = req_scores$biosketch,
        cosine = req_scores$cosine,
        jsd = req_scores$jsd,
        Rank = NA_integer_,
        Decision = "Requested (explicit)",
        Selected = TRUE,
        BestTopic = as.integer(unlist(mapply(best_topic_idx, req_scores$request, req_scores$biosketch, MoreArgs = list(RF = RF, BF = BF)), use.names = FALSE)),
        BestTopicContribution = as.numeric(unlist(mapply(best_topic_contrib, req_scores$request, req_scores$biosketch, MoreArgs = list(RF = RF, BF = BF)), use.names = FALSE))
      )
    } else {
      tibble(
        request = character(), requested = character(), biostatistician = character(), biosketch = character(),
        cosine = numeric(), jsd = numeric(), Rank = integer(),
        Decision = character(), Selected = logical(),
        BestTopic = integer(), BestTopicContribution = numeric()
      )
    }

    matched_requests <- unique(req_rows$request)
    auto_rows <- ranked |>
      dplyr::left_join(
        requested_tbl |> dplyr::select(request, requested_key),
        by = "request"
      ) |>
      dplyr::filter(is.na(requested_key) | collaborator_key != requested_key) |>
      dplyr::select(-requested_key) |>
      dplyr::group_by(request) |>
      dplyr::slice_head(n = as.integer(input$top_k)) |>
      dplyr::mutate(Rank = dplyr::row_number()) |>
      dplyr::ungroup() |>
      mutate(
        requested = NA_character_,
        Decision = "Auto candidate",
        has_req = request %in% matched_requests,
        Selected = ifelse(!has_req & Rank == 1, TRUE, FALSE),
        BestTopic = as.integer(unlist(mapply(best_topic_idx, request, biosketch, MoreArgs = list(RF = RF, BF = BF)), use.names = FALSE)),
        BestTopicContribution = as.numeric(unlist(mapply(best_topic_contrib, request, biosketch, MoreArgs = list(RF = RF, BF = BF)), use.names = FALSE))
      ) |>
      select(request, requested, biostatistician, biosketch, cosine, jsd, Rank, Decision, Selected, BestTopic, BestTopicContribution)

    out <- bind_rows(req_rows, auto_rows) |>
      mutate(
        Cosine = round(as.numeric(cosine), 4),
        JSD    = round(as.numeric(jsd), 4),
        `Best Topic` = as.integer(BestTopic),
        `Best Topic Contribution` = round(as.numeric(BestTopicContribution), 4)
      ) |>
      left_join(terms_map, by = c("Best Topic" = "topic")) |>
      rename(`Best Topic Terms` = top_terms,
             Request = request,
             RequestedOverride = requested)

    out <- out |>
      group_by(Request) |>
      mutate(
        has_requested = any(Decision == "Requested (explicit)"),
        Rank = ifelse(Decision == "Requested (explicit)", 1L,
                      ifelse(has_requested, Rank + 1L, Rank))
      ) |>
      ungroup()

    out <- out |>
      mutate(
        Biostatistician = coalesce(biosketch, ""),
        Biostatistician = if_else(
          Decision == "Requested (explicit)",
          paste0(Biostatistician, " (REQUESTED)"),
          Biostatistician
        ),
        `Best Topic Terms` = coalesce(`Best Topic Terms`, "")
      ) |>
      select(
        Rank, Request, Biostatistician,
        Cosine, JSD, `Best Topic`, `Best Topic Contribution`, `Best Topic Terms`
      ) |>
      arrange(Request, Rank)

    out[] <- lapply(out, function(col) if (is.list(col)) as.character(col) else col)
    out
  })

  # Bundled descriptions are displayed for context; matching still uses the original files.
  embedding_description_candidates <- reactive({
    req(input$text_engine == "improved_cb", input$embedding_plot_request)
    final_table_data() |>
      dplyr::filter(Request == input$embedding_plot_request, is.finite(Cosine)) |>
      dplyr::arrange(Rank)
  })

  output$embedding_request_picker <- renderUI({
    req(input$text_engine == "improved_cb")
    results <- final_table_data()
    requests <- .sort_sample_requests(unique(results$Request[is.finite(results$Cosine)]))
    req(length(requests) > 0)
    selected <- isolate(input$embedding_plot_request)
    if (is.null(selected) || !selected %in% requests) selected <- requests[[1]]
    selectInput("embedding_plot_request", "Request",
                choices = requests, selected = selected, width = "100%")
  })

  output$embedding_collaborator_picker <- renderUI({
    candidates <- embedding_description_candidates()
    req(nrow(candidates) > 0)
    choices <- stats::setNames(as.character(seq_len(nrow(candidates))),
                              candidates$Biostatistician)
    selected <- isolate(input$embedding_description_collaborator)
    if (is.null(selected) || !selected %in% unname(choices)) selected <- unname(choices)[[1]]
    selectInput("embedding_description_collaborator", "Ranked collaborator",
                choices = choices, selected = selected, width = "100%")
  })

  # Each paragraph stays separate for readable panels and editable source documents.
  description_paragraphs <- function(path) {
    tryCatch({
      text <- switch(tolower(tools::file_ext(path)),
        docx = read_docx_to_text(path),
        txt = read_txt_to_text(path),
        pdf = paste(pdftools::pdf_text(path), collapse = "\n"),
        "")
      lines <- trimws(strsplit(text, "\n", fixed = TRUE)[[1]])
      lines[nzchar(lines)]
    }, error = function(e) character())
  }

  collaborator_description_index <- reactive({
    files <- if (dir.exists("research_interests")) {
      list.files("research_interests", pattern = "\\.(docx|txt|pdf)$",
                 full.names = TRUE, ignore.case = TRUE)
    } else character()
    number <- stringr::str_match(basename(files),
                                "(?i)^biostatistician_([0-9]+)_summary")[, 2]
    tibble::tibble(
      key = .collaborator_key(paste("Biostatistician", number)),
      path = files
    ) |>
      dplyr::filter(!is.na(number)) |>
      dplyr::distinct(key, .keep_all = TRUE)
  })

  output$embedding_description_panels <- renderUI({
    candidates <- embedding_description_candidates()
    selected <- suppressWarnings(as.integer(input$embedding_description_collaborator))
    req(length(selected) == 1L, !is.na(selected),
        selected >= 1L, selected <= nrow(candidates))
    collaborator <- sub("\\s*\\(REQUESTED\\)$", "",
                        candidates$Biostatistician[[selected]])
    request_id <- input$embedding_plot_request
    number <- suppressWarnings(as.integer(stringr::str_match(
      request_id, "(?i)^sample_request_([0-9]+)\\.")[, 2]))
    synopsis <- request_synopsis_index()
    synopsis <- synopsis[!is.na(number) & synopsis$number == number, , drop = FALSE]
    request_lines <- if (nrow(synopsis)) description_paragraphs(synopsis$path[[1]]) else character()
    overview_start <- which(tolower(request_lines) == "project overview")
    if (length(overview_start)) {
      overview_start <- overview_start[[1]]
      overview_end <- which(
        seq_along(request_lines) > overview_start &
          tolower(request_lines) == "statistical support requested"
      )
      overview_end <- if (length(overview_end)) overview_end[[1]] else length(request_lines) + 1L
      request_lines <- request_lines[
        seq_along(request_lines) > overview_start &
          seq_along(request_lines) < overview_end
      ]
    } else {
      request_lines <- character()
    }

    profiles <- collaborator_description_index()
    profile <- profiles[profiles$key == .collaborator_key(collaborator), , drop = FALSE]
    bio_lines <- if (nrow(profile)) description_paragraphs(profile$path[[1]]) else character()
    bio_lines <- bio_lines[!grepl("(?i)^biostatistician\\s+[0-9]+\\s*$", bio_lines, perl = TRUE)]
    bio_lines <- gsub("(?i)\\bBiostatistician\\s+[0-9]+\\b",
                      collaborator, bio_lines, perl = TRUE)

    paragraphs <- function(lines, unavailable) {
      if (!length(lines)) return(p(class = "text-muted", unavailable))
      lapply(lines, function(line) {
        if (line %in% c("Project overview", "Statistical support requested")) {
          h4(line)
        } else p(line)
      })
    }
    tags$div(class = "aid-description-grid",
      tags$section(class = "aid-description-panel",
        h3("Research request"),
        p(class = "aid-description-label", request_id),
        paragraphs(request_lines, "A bundled project overview is not available for this request.")
      ),
      tags$section(class = "aid-description-panel",
        h3("Collaborator expertise"),
        p(class = "aid-description-label", collaborator),
        paragraphs(bio_lines, "A bundled expertise description is not available for this collaborator.")
      )
    )
  })


  output$final_table <- renderDT({
    df <- final_table_data()
    if (nrow(df) == 0) {
      df <- tibble(
        Rank = 1L,
        Request = "No results yet",
        Biostatistician = "",
        Cosine = NA_real_,
        JSD = NA_real_,
        `Best Topic` = NA_integer_,
        `Best Topic Contribution` = NA_real_,
        `Best Topic Terms` = ""
      )
    }
    datatable(
      df,
      options = list(pageLength = 20, autoWidth = TRUE),
      rownames = FALSE
    )
  })

  output$download_stopwords <- downloadHandler(
    filename = function() {
      paste0("stopwords_", Sys.Date(), ".csv")
    },
    content = function(file) {
      sw <- all_stopwords()
      utils::write.csv(sw, file, row.names = FALSE)
    }
  )

  output$download_final_table <- downloadHandler(
    filename = function() {
      engine <- ifelse((input$text_engine %||% "lda") == "improved_cb", "llm", "lda")
      paste0("final_decision_", engine, "_", Sys.Date(), ".csv")
    },
    content = function(file) {
      df <- final_table_data()
      utils::write.csv(df, file, row.names = FALSE)
    }
  )

}

# ---- Run App ----
shinyApp(ui, server)
