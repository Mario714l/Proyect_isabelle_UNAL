 theory funciones
 imports Main
 HOL.Set
 HOL.Finite_Set
 HOL.Fun

begin
section \<open> Funciones \<close>
text \<open>
La teoría de funciones es HOL/Fun.thy.
\<close>
subsection \<open> Nociones básicas de funciones \<close>

text \<open>
Principio de extensionalidad para funciones:

\<sqdot> ext: (\<and>x. f x = g x) =\<Rightarrow> f = g

Actualización de funciones
\<sqdot> fun_upd_apply: (f(x := y)) z = (if z = x then y else f z)
\<sqdot> fun_upd_upd: f(x := y, x := z) = f(x := z)

Función identidad
\<sqdot> id_def: id \<equiv> \<lambda>x. x

Composición de funciones:
\<sqdot> o_def: f \<circ> g = (\<lambda>x. f (g x))

Asociatividad de la composición:
\<sqdot> o_assoc: f \<circ> (g \<circ> h) = (f \<circ> g) \<circ> h
\<close>

subsection \<open> Funciones inyectivas, sobreyectivas y biyectivas \<close>

text \<open>
Función inyectiva sobre A:
\<sqdot> inj_on_def: inj_on f A \<equiv> \<forall>x\<in>A. \<forall>y\<in>A. f x = f y \<longrightarrow> x = y

Nota. "inj f" es una abreviatura de "inj_on f UNIV".

Función sobreyectiva:

\<sqdot> surj_def: surj f \<equiv> \<forall>y. \<exists>x. y = f x

Función biyectiva:

\<sqdot> bij_def: bij f \<equiv> inj f \<and> surj f 

Relación Inversa de una función:

inv f \<equiv> (\<lambda>y. SOME x. f x = y)

Propiedades de las funciones inversas:

\<sqdot> inv_f_f: inj f =\<Rightarrow> inv f (f x) = x
\<sqdot> surj_f_inv_f: surj f =\<Rightarrow> f (inv f y) = y
\<sqdot> inv_inv_eq: bij f =\<Rightarrow> inv (inv f) = f

Igualdad de funciones (por extensionalidad):

\<sqdot> fun_eq_iff: (f = g) = (\<forall>x. f x = g x)

\<close>

lemma
assumes h: "inj f"
shows "(f \<circ> g = f \<circ> h) = (g = h)"
proof
  assume 1: "f \<circ> g = f \<circ> h"
  thus "g = h" using assms  by (simp add:fun_eq_iff inj_on_def)
  next
  assume hip: "g = h" show "f \<circ> g = f \<circ> h"
  proof
    fix x
    have "g(x) = h(x)" using fun_eq_iff hip  by simp
    hence  "f (g x) = f (h x)" by simp
    thus "(f \<circ> g) x = (f \<circ> h) x" by simp    
  qed
qed

thm fun_eq_iff
thm ext


text \<open>
Una demostración más detallada es la siguiente
\<close>
lemma
assumes "inj f"
shows "(f \<circ> g = f \<circ> h) = (g = h)"
proof(rule iffI)
  assume 1:"f \<circ> g = f \<circ> h"
  show "g = h"
  proof(rule ext)
  fix x
    have "(f \<circ> g)(x) = (f \<circ> h)(x)" using 1 by simp
    hence "f(g(x)) = f(h(x))" by simp
    thus "g(x) = h(x)" using assms by (simp add:inj_on_def)
  qed
next
  assume 1: "g = h"
  show "f \<circ> g = f \<circ> h"
  proof
    fix x
    have "(f \<circ> g) x = f(g(x))" by simp
    also have "\<dots> = f(h(x))" using 1 by simp
    also have "\<dots> = (f \<circ> h) x" by simp
    finally show "(f \<circ> g) x = (f \<circ> h) x" by simp
  qed
qed

subsubsection \<open> Función imagen \<close>

text \<open>
Imagen de un conjunto mediante una función:
\<sqdot> image_def: f ‘ A = {y. (\<exists>x\<in>A. y = f x)}

Propiedades de la imagen:

\<sqdot> image_compose: (f \<circ> g)‘r = f‘g‘r
\<sqdot> image_Un: f‘(A \<union> B) = f‘A \<union> f‘B
\<sqdot> image_Int: inj f =\<Rightarrow> f‘(A \<inter> B) = f‘A \<inter> f‘B

Ejemplos de demostraciones triviales de propiedades de la imagen.
\<close>

lemma "f ` A \<union> g ` A = (\<Union>x\<in>A. {f x, g x})"
proof (rule equalityI)
  show "f ` A \<union> g ` A \<subseteq> (\<Union>x\<in>A. {f x, g x})"
  proof
    fix y
    assume H: "y \<in> f ` A \<union> g ` A"
    then show "y \<in> (\<Union>x\<in>A. {f x, g x})"
    proof(rule UnE)
      assume "y \<in> f ` A"
      then obtain x where x: "x \<in> A" and y: "y = f x"
        by (rule imageE)
      have "f x \<in> {f x, g x}"
        by (rule insertI1)
      then have "f x \<in> (\<Union>x\<in>A. {f x, g x})"
        using x by blast
      then show ?thesis
        using y by simp
    next
      assume "y \<in> g ` A"
      then obtain x where x: "x \<in> A" and y: "y = g x"
        by (rule imageE)
      have "g x \<in> {f x, g x}" using insertI2 by auto
      then have "g x \<in> (\<Union>x\<in>A. {f x, g x})"
        using x by blast
      then show ?thesis
        using y by simp
    qed
  qed
next
  show "(\<Union>x\<in>A. {f x, g x}) \<subseteq> f ` A \<union> g ` A"
  proof
    fix y
    assume H: "y \<in> (\<Union>x\<in>A. {f x, g x})"
    then obtain x where x: "x \<in> A" and y: "y \<in> {f x, g x}"
      by blast
    from y show "y \<in> f ` A \<union> g ` A"
    proof(rule insertE) (* {f x, g x} = insert (f x) (insert (g x) {}) *)
      assume "y = f x"
      then have "y \<in> f ` A"
        using x  rev_image_eqI 
        by auto
      then show ?thesis
        by (rule UnI1)
    next
      {assume "y = g x"
      then have "y \<in> g ` A"
        using x rev_image_eqI 
        by auto}
      then show ?thesis using UnI2 x y 
      by  auto
    qed
  qed
qed

lemma "f` A \<union> g` A = (\<Union>x\<in>A. {f x, g x})"
  by auto

lemma "f`{(x,y). P x y} = {f(x,y) | x y. P x y}"
  by auto

text \<open>
El rango de una función ("range f") es la imagen del universo ("f‘UNIV").

Imagen inversa de un conjunto:
\<sqdot> vimage_def: f -‘ B \<equiv> {x. f x : B}

Propiedad de la imagen inversa de un conjunto:
\<sqdot> vimage_Compl: f -‘ (-A) = -(f -‘ A)
\<close>

lemma 
  assumes "- (f ` X) = g ` (-X)" and  "f a = g b" and "a \<in> X"
  shows "b\<in> X"
proof (rule ccontr) 
  assume "b \<notin> X" show False
  proof -
    let ?y = "g b"      
    from `b \<notin> X` have "b \<in> -X" by simp
    hence "?y \<in> g `(-X)" using image_def by simp
    with  assms(1) have "?y \<in> -(f ` X)" by simp
    with `f a = g b` have  "f a \<in> -(f ` X)" by simp
    hence "f a \<notin> f ` X" by simp
    moreover      
    from `a \<in> X` have "f a \<in> f `X" by blast
    ultimately show False by contradiction
  qed
qed

lemma 
  assumes  "-(f ` X) = g ` (-X)" 
  shows "surj (\<lambda> z. if z \<in> X then f z else g z)"
proof (unfold surj_def)
  let ?h = "\<lambda> z. if z \<in> X then f z else g z"
  show "\<forall>y. \<exists>x. y = ?h(x)"
  proof
    fix y
    show " \<exists>x. y = ?h(x)"
    proof cases
      assume "y\<in>(f ` X)"
      hence "\<exists>x \<in> X. y = f x" by (simp add:image_def)
      hence  "\<exists>x \<in> X. y = ?h(x)" by simp
      thus "\<exists>x. y = ?h(x)" by blast     
    next
      assume "y \<notin>(f ` X)"     
      hence "y \<in> -(f ` X)" by simp 
      with assms have "y\<in> g `(-X)" by simp
      hence "\<exists>x \<in> -X. y = g x" by (simp add:image_def)
      hence "\<exists>x \<in> -X. y = ?h(x)" by simp
      thus "\<exists>x. y = ?h(x)" by blast
    qed
  qed
qed 

text \<open>
Ejemplo: La imagen de un conjunto finito no tiene más elementos que
el conjunto. Es \<le> y no =, porque f x puede estar ya en f ` F.
\<close>

lemma card_imagen:
  assumes "finite A"
  shows "card (f ` A) \<le> card A"
  using assms
proof (induct rule: finite_induct)
  case empty
  show ?case by simp
next
  case (insert x F)
  have "card (f ` insert x F) = card (insert (f x) (f ` F))"
    by simp
  also have "\<dots> \<le> card (f ` F) + 1"
    by (simp add: card_insert_le_m1)
  also have "\<dots> \<le> card F + 1"
    using insert.hyps(3) by simp
  also have "\<dots> = card (insert x F)"
    using insert.hyps(1,2) by simp
  finally show ?case .
qed

text \<open>Finite sets are the images of initial segments of natural numbers\<close>

lemma finite_imp_nat_seg_image_inj_on:
  assumes "finite A"
  shows "\<exists>(n::nat) f. A = f ` {i. i < n} \<and> inj_on f {i. i < n}"
  using assms
proof induct
  case empty
  show ?case
  proof
    show "\<exists>f. {} = f ` {i::nat. i < 0} \<and> inj_on f {i. i < 0}"
      by simp
  qed
next
  case (insert a A)
  have notinA: "a \<notin> A" by fact
  from insert.hyps obtain n f where "A = f ` {i::nat. i < n}" "inj_on f {i. i < n}"
    by blast
  then have "insert a A = f(n:=a) ` {i. i < Suc n}" and "inj_on (f(n:=a)) {i. i < Suc n}"
    using notinA by (auto simp add: image_def Ball_def inj_on_def less_Suc_eq)
  then show ?case by blast
qed


end