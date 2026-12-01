(* Funciones --- ejercicios.
   Basados en la teoría vista en clase isabelle/funciones.thy.
   Dificultad: [*] básico, [**] medio, [***] avanzado. *)

theory Ejercicios_funciones
  imports Main
begin

chapter \<open>Funciones --- ejercicios\<close>

text \<open>
  Instrucciones:
  \<^item> Sustituya cada \<open>oops\<close> por una demostración.
  \<^item> Antes de demostrar, pruebe el enunciado con \<open>quickcheck\<close> (o con
    \<open>nitpick\<close>, donde se indique).
  \<^item> Donde se pida \<^bold>\<open>demostración detallada\<close>, nombre la regla o la
    ecuación de cada paso, como en las demostraciones detalladas de
    clase. Para ver una regla, escriba \<open>thm\<close> y su nombre.
  \<^item> Donde no se pida, puede usar \<open>simp\<close>, \<open>auto\<close> o \<open>blast\<close>.
  \<^item> Puede usar, en cualquier ejercicio, los lemas de ejercicios
    anteriores.
\<close>

section \<open>Parte A --- Extensionalidad, composición y actualización\<close>

text \<open>
  Reglas y ecuaciones de esta parte:
  \<^item> \<open>ext\<close>: dos funciones son iguales si coinciden en cada punto;
  \<^item> \<open>comp_apply\<close>: \<open>(f \<circ> g) x = f (g x)\<close>;
  \<^item> \<open>id_apply\<close>: \<open>id x = x\<close>;
  \<^item> \<open>fun_upd_apply\<close>: \<open>(f(x := y)) z = (if z = x then y else f z)\<close>.
\<close>

text \<open>
  Ejercicio A1 [*]. La identidad es neutra para la composición.
  Demostración detallada: \<open>proof (rule ext)\<close> y, en cada paso,
  \<open>simp only:\<close> con \<open>comp_apply\<close> o \<open>id_apply\<close>.
\<close>
lemma ejercicio_A1: "f \<circ> id = f"
  oops

text \<open>
  Ejercicio A2 [*]. La composición es asociativa (en la biblioteca es
  \<open>o_assoc\<close>; aquí no se puede usar). Demostración detallada, como A1.
\<close>
lemma ejercicio_A2: "(f \<circ> g) \<circ> h = f \<circ> (g \<circ> h)"
  oops

text \<open>
  Ejercicio A3 [*]. Las dos propiedades básicas de la actualización: en
  el punto actualizado vale el valor nuevo (A3a) y en los demás puntos
  no cambia nada (A3b). Use \<open>fun_upd_apply\<close>.
\<close>
lemma ejercicio_A3a: "(f(x := y)) x = y"
  oops

lemma ejercicio_A3b: "a \<noteq> x \<Longrightarrow> (f(x := y)) a = f a"
  oops

text \<open>
  Ejercicio A4 [**]. Actualizar con el valor que ya tenía no cambia la
  función. Use \<open>ext\<close> y, para cada punto \<open>a\<close>, distinga casos con
  \<open>cases "a = x"\<close>.
\<close>
lemma ejercicio_A4: "f(x := f x) = f"
  oops

text \<open>
  Ejercicio A5 [**]. Si se actualizan dos puntos \<^bold>\<open>distintos\<close>, el orden no
  importa (en la biblioteca es \<open>fun_upd_twist\<close>; aquí no se puede usar).
  \<questiondown>Dónde se usa la hipótesis \<open>a \<noteq> c\<close>?
\<close>
lemma ejercicio_A5: "a \<noteq> c \<Longrightarrow> m(a := b, c := d) = m(c := d, a := b)"
  oops


section \<open>Parte B --- Inyectivas, sobreyectivas y biyectivas\<close>

text \<open>
  Reglas de esta parte:
  \<^item> \<open>injI\<close>: \<open>(\<And>x y. f x = f y \<Longrightarrow> x = y) \<Longrightarrow> inj f\<close>;
  \<^item> \<open>injD\<close>: \<open>\<lbrakk>inj f; f x = f y\<rbrakk> \<Longrightarrow> x = y\<close>;
  \<^item> \<open>surj_def\<close>: \<open>surj f \<longleftrightarrow> (\<forall>y. \<exists>x. y = f x)\<close>; para demostrar
    \<open>surj f\<close>, empiece con \<open>unfolding surj_def\<close>;
  \<^item> \<open>surjD\<close>: \<open>surj f \<Longrightarrow> \<exists>x. y = f x\<close>; el testigo se saca con
    \<open>obtain\<close> y \<open>exE\<close>;
  \<^item> \<open>bijI\<close>, \<open>bij_is_inj\<close>, \<open>bij_is_surj\<close>;
  \<^item> \<open>inv_f_f\<close>: \<open>inj f \<Longrightarrow> inv f (f x) = x\<close>.
\<close>

text \<open>
  Ejercicio B1 [*]. La composición de inyectivas es inyectiva.
  Demostración detallada, con \<open>injI\<close> e \<open>injD\<close>.
\<close>
lemma ejercicio_B1: "\<lbrakk>inj f; inj g\<rbrakk> \<Longrightarrow> inj (f \<circ> g)"
  oops

text \<open>
  Ejercicio B2 [**]. La composición de sobreyectivas es sobreyectiva.
  Demostración detallada, con \<open>surjD\<close>, \<open>exE\<close> y \<open>exI\<close>.
\<close>
lemma ejercicio_B2: "\<lbrakk>surj f; surj g\<rbrakk> \<Longrightarrow> surj (f \<circ> g)"
  oops

text \<open>
  Ejercicio B3 [*]. La composición de biyectivas es biyectiva. Sin
  repetir las demostraciones: use B1, B2 y las reglas de \<open>bij\<close>.
\<close>
lemma ejercicio_B3: "\<lbrakk>bij f; bij g\<rbrakk> \<Longrightarrow> bij (f \<circ> g)"
  oops

text \<open>
  Ejercicio B4 [**]. Si \<open>f \<circ> g\<close> es inyectiva, \<open>g\<close> lo es.
\<close>
lemma ejercicio_B4: "inj (f \<circ> g) \<Longrightarrow> inj g"
  oops

text \<open>
  Ejercicio B5 [**]. \<questiondown>Y \<open>f\<close>? Aquí \<open>quickcheck\<close> no encuentra el
  contraejemplo: pruebe con \<open>nitpick\<close>, que busca contraejemplos en
  dominios finitos, y explique en un \<open>text\<close> el que encuentre.
\<close>
lemma "inj (f \<circ> g) \<Longrightarrow> inj f"
  oops

text \<open>Lo que sí es cierto, para sobreyectivas:\<close>
lemma ejercicio_B5: "surj (f \<circ> g) \<Longrightarrow> surj f"
  oops

text \<open>
  Ejercicio B6 [**]. La inversa de una inyectiva deshace la función.
  Use \<open>ext\<close> e \<open>inv_f_f\<close>.
\<close>
lemma ejercicio_B6: "inj f \<Longrightarrow> inv f \<circ> f = id"
  oops

text \<open>
  Ejercicio B7 [***]. En clase se demostró que una función inyectiva
  se puede cancelar por la izquierda:
    \<open>inj f \<Longrightarrow> (f \<circ> g = f \<circ> h) = (g = h)\<close>.
  Demuestre el resultado dual: una sobreyectiva se cancela por la
  derecha. Sugerencia: para ver que \<open>g y = h y\<close>, saque con \<open>surjD\<close> un
  \<open>x\<close> tal que \<open>y = f x\<close>.
\<close>
lemma ejercicio_B7:
  assumes "surj f"
  shows "(g \<circ> f = h \<circ> f) = (g = h)"
  oops

text \<open>
  Ejercicio B8 [**]. Duplicar es inyectivo en los naturales (B8a), pero
  no sobreyectivo (B8b): \<questiondown>qué número no es el doble de ninguno?
\<close>
lemma ejercicio_B8a: "inj (\<lambda>n::nat. 2 * n)"
  oops

lemma ejercicio_B8b: "\<not> surj (\<lambda>n::nat. 2 * n)"
  oops

text \<open>
  Ejercicio B9 [**]. Sumar 1 es biyectivo en los enteros. \<questiondown>Lo es en
  los naturales?
\<close>
lemma ejercicio_B9: "bij (\<lambda>x::int. x + 1)"
  oops


section \<open>Parte C --- Imagen e imagen inversa\<close>

text \<open>
  Reglas de esta parte:
  \<^item> \<open>imageI\<close>: \<open>x \<in> A \<Longrightarrow> f x \<in> f ` A\<close>;
  \<^item> \<open>image_eqI\<close>: \<open>\<lbrakk>y = f x; x \<in> A\<rbrakk> \<Longrightarrow> y \<in> f ` A\<close>;
  \<^item> \<open>imageE\<close>: de \<open>y \<in> f ` A\<close> se obtiene \<open>x\<close> con \<open>y = f x\<close> y
    \<open>x \<in> A\<close> (con \<open>obtain\<close>);
  \<^item> \<open>vimageI2\<close>: \<open>f a \<in> B \<Longrightarrow> a \<in> f -` B\<close>;
  \<^item> \<open>vimageD\<close>: \<open>a \<in> f -` B \<Longrightarrow> f a \<in> B\<close>.
\<close>

text \<open>
  Ejercicio C1 [**]. La imagen distribuye sobre la unión (en la
  biblioteca es \<open>image_Un\<close>; aquí no se puede usar). Demostración
  detallada, con \<open>imageE\<close>, \<open>image_eqI\<close> y las reglas de la unión.
\<close>
lemma ejercicio_C1: "f ` (A \<union> B) = f ` A \<union> f ` B"
  oops

text \<open>
  Ejercicio C2 [*]. Con la intersección solo vale una inclusión.
\<close>
lemma ejercicio_C2: "f ` (A \<inter> B) \<subseteq> f ` A \<inter> f ` B"
  oops

text \<open>
  Ejercicio C3 [***]. Compruebe con \<open>quickcheck\<close> que la otra inclusión
  es falsa, y explique el contraejemplo.
\<close>
lemma "f ` (A \<inter> B) = f ` A \<inter> f ` B"
  oops

text \<open>
  Con \<open>f\<close> inyectiva sí vale la igualdad (en la biblioteca es
  \<open>image_Int\<close>). Demostración detallada: en la inclusión difícil, saque
  con \<open>imageE\<close> un \<open>a \<in> A\<close> y un \<open>b \<in> B\<close> con la misma imagen, y use
  \<open>injD\<close> para ver que son el mismo.
\<close>
lemma ejercicio_C3: "inj f \<Longrightarrow> f ` (A \<inter> B) = f ` A \<inter> f ` B"
  oops

text \<open>
  Ejercicio C4 [*]. La imagen inversa sí distribuye sobre la unión.
\<close>
lemma ejercicio_C4: "f -` (A \<union> B) = f -` A \<union> f -` B"
  oops

text \<open>
  Ejercicio C5 [**]. Imagen e imagen inversa no son inversas una de la
  otra, pero se cumplen estas dos inclusiones. Demostración detallada.
  \<questiondown>Por qué no son igualdades? Busque contraejemplos con \<open>quickcheck\<close>.
\<close>
lemma ejercicio_C5a: "f ` (f -` B) \<subseteq> B"
  oops

lemma ejercicio_C5b: "A \<subseteq> f -` (f ` A)"
  oops

text \<open>
  Ejercicio C6 [*]. La imagen por una composición. Búsquelo con
  \<open>find_theorems\<close> o demuéstrelo con \<open>auto\<close>.
\<close>
lemma ejercicio_C6: "(f \<circ> g) ` A = f ` (g ` A)"
  oops

text \<open>
  Ejercicio C7 [***]. En clase se vio \<open>card_imagen\<close>:
  \<open>card (f ` A) \<le> card A\<close>. Con \<open>f\<close> inyectiva sobre \<open>A\<close> vale la
  igualdad. Inducción sobre conjuntos finitos, como \<open>card_imagen\<close>; en el
  paso, la hipótesis \<open>inj_on f (insert x F)\<close> llega como
  \<open>insert.prems\<close> y hay que ver que \<open>f x \<notin> f ` F\<close>.
\<close>
lemma ejercicio_C7:
  assumes "finite A" and "inj_on f A"
  shows "card (f ` A) = card A"
  oops

text \<open>
  Ejercicio C8 [*]. Ser sobreyectiva es tener como rango todo el
  universo.
\<close>
lemma ejercicio_C8: "surj f \<longleftrightarrow> range f = UNIV"
  oops

end
