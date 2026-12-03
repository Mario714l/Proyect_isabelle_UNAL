import glob
from pypdf import PdfReader

for pdf in glob.glob("../../Recursos/*.pdf"):
    print("=== Archivo:", pdf)
    reader = PdfReader(pdf)
    for i, page in enumerate(reader.pages):
        txt = page.extract_text() or ""
        if "Anexo" in txt or "anexo" in txt:
            print(f"--- Página {i+1} ---")
            print(txt)
