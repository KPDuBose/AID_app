# AID_app

AID is an R Shiny app for exploring matches between research requests and collaborator biosketches. It supports LDA topic modeling and semantic similarity using Ollama embeddings.

## Run locally

In R, install the app dependencies:

    install.packages(c(
      "shiny", "pdftools", "officer", "dplyr", "tidytext", "tidyr",
      "stringr", "ggplot2", "scales", "topicmodels", "tm", "text2vec",
      "readxl", "purrr", "DT", "tibble", "janitor", "rlang", "tidyselect",
      "philentropy", "broom", "ollamar", "httr2"
    ))

From the repository directory, run:

    shiny::runApp(".")

Open **Matching** and click **Run** with the bundled fictional request and biosketches. Choose **LDA-Based (Topic)** to run without Ollama. For **Embedding-Based (Semantic)**, start Ollama and install the model selected in the app. For the default model, run:

    ollama pull snowflake-arctic-embed2:latest

The **Reference Documents** tab contains an editable synopsis and short profiles for the fictional examples. The **Tutorial** explains the matching controls and outputs. For a managed deployment, provision R and Ollama for the app process and keep the example directories beside app.R.

The Contact form is disabled until the app process receives an AID_WEB3FORMS_KEY environment variable for that deployment.

Created by the [Cancer Biostatistics Shared Resource](https://uofuhealth.utah.edu/huntsman/shared-resources/cancer-biostatistics), Huntsman Cancer Institute, University of Utah.
