import os, json

# 1. Arreglar codificación de config1.py quitando caracteres especiales
with open('config1.py', 'r', encoding='latin1') as f:
    txt = f.read()
txt = txt.replace('Reanudaci\xf3n', 'Reanudacion').replace('\xf3', 'o').replace('\xed', 'i')
with open('config1.py', 'w', encoding='utf-8') as f:
    f.write(txt)

# 2. Reconstruir respuestas_config1.json desde el registro historico
respuestas = {}
jsonl_path = os.path.join('registros', 'config1.jsonl')
if os.path.exists(jsonl_path):
    with open(jsonl_path, 'r', encoding='utf-8') as f:
        for line in f:
            if line.strip():
                try:
                    data = json.loads(line)
                    k = data.get('id') or data.get('pregunta_id') or data.get('ejercicio')
                    v = data.get('crudo') or data.get('respuesta') or data.get('response')
                    if k and v:
                        respuestas[k] = v
                except: pass

with open('respuestas_config1.json', 'w', encoding='utf-8') as f:
    json.dump(respuestas, f, ensure_ascii=False, indent=2)

print(f"EXITO: Se recuperaron {len(respuestas)} respuestas previas en respuestas_config1.json")
