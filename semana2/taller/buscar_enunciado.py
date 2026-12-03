import os
from pypdf import PdfReader

for root, _, files in os.walk("../.."):
    for fn in files:
        if fn.lower().endswith(".pdf") and "Libros" not in root:
            ruta = os.path.join(root, fn)
            print("=== Archivo:", ruta)
            reader = PdfReader(ruta)
            for i, page in enumerate(reader.pages):
                txt = page.extract_text() or ""
                if "anexo" in txt.lower():
                    print(f"--- Página {i+1} ---")
                    print(txt)
