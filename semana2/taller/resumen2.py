import json

with open('informe_c2.json', 'r', encoding='utf-8') as f:
    d = json.load(f)

print(f"Total evaluadas: {len(d)}")
print(f"Verificadas por Isabelle: {sum(1 for x in d if x.get('verificada'))}")
print(f"Aceptadas con estilo: {sum(1 for x in d if x.get('aceptada'))}")
