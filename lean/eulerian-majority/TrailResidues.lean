import Std

/-!
Finite arithmetic in Sections 3 and 4. Does not formalize the ambient graph.
A side (a,b) represents two trails of lengths a and b modulo three.
-/
namespace TrailResidues
abbrev R := Fin 3
abbrev Side := R × R

def fits (l : List R) : Bool :=
  (l.count 0 == 3 && l.count 1 == 1) ||
  (l.count 0 == 2 && l.count 2 == 2) ||
  (l.count 0 == 1 && l.count 1 == 1 && l.count 2 == 2) ||
  (l.count 1 == 3 && l.count 2 == 1)

-- Keep p. Join across the two other sides in either order, or close each.
def keep (p q s : Side) : Bool :=
  fits [p.1,p.2,q.1+s.1,q.2+s.2] ||
  fits [p.1,p.2,q.1+s.2,q.2+s.1] ||
  (p.1 == 2 && p.2 == 2 && q.1+q.2 == 2 && s.1+s.2 == 2)

def triangle (p q s : Side) : Bool :=
  keep p q s || keep q p s || keep s p q

def line (x y z a b : R) : Bool :=
  triangle (1,x) (1,1+b) (y,z+a) || triangle (1,x+y) (1,1+z) (a,b)

-- Three spokes contribute 0 modulo three.
theorem core :
    ∀ x y z a b : R, x+y+z+a+b = 0 ∨
      (line x y z a b || line x y z b a ||
       line x z y a b || line x z y b a) = true := by
  decide

def exceptions (p q s : Side) : Bool :=
  let d := [p,q,s]
  let w := [p.1,p.2,q.1,q.2,s.1,s.2]
  let r := w.sum
  r == 0 || triangle p q s ||
  (r == 1 && d.all (fun z => z.1 == 1 || z.2 == 1) &&
             d.any (fun z => z.1 == 1 && z.2 == 1)) ||
  (r == 2 && w.count 0 == 4 && w.count 1 == 2)

theorem triangleCheck :
    ∀ x y a b : R, exceptions (1,x) (1,y) (a,b) = true := by
  decide

-- A word stores residue, initial color, and step (2 means minus one).
structure Word where
  r : R
  c : R
  s : R

def src (w : Word) := (w.c, w.c+w.s)
def dst (w : Word) := (w.c+(w.r-1)*w.s, w.c+(w.r-2)*w.s)

def block (l : List (R × R)) (k : R) : Bool :=
  l.length == 4 &&
  [0,1,2].all (fun c => (l.map Prod.fst).count c == (if c == k then 2 else 1)) &&
  l.all (fun z => z.2 != k)

def excess (ws : List Word) : Bool :=
  let e := ws.flatMap (fun w => match w.r.val with
    | 0 => []
    | 1 => [w.c]
    | _ => [w.c,w.c+w.s])
  let colors : List R := [0,1,2]
  ws.all (fun w => w.s != 0) &&
  colors.all (fun i => colors.all (fun j => decide (e.count i ≤ e.count j + 1)))

def opened (ws : List Word) (u v : R) : Bool :=
  u != v && block (ws.map src) u && block (ws.map dst) v && excess ws

def closed (a b c d : Word) : Bool :=
  block [src a, dst a, src b, src d] 2 &&
  block [dst b, src c, dst c, dst d] 1 && excess [a,b,c,d]

theorem words :
    opened [⟨0,0,1⟩,⟨0,2,2⟩,⟨0,0,1⟩,⟨1,1,1⟩] 0 2 = true ∧
    opened [⟨0,0,1⟩,⟨0,2,2⟩,⟨2,0,1⟩,⟨2,1,1⟩] 0 2 = true ∧
    opened [⟨1,1,2⟩,⟨2,2,1⟩,⟨0,0,1⟩,⟨2,2,1⟩] 2 0 = true ∧
    opened [⟨1,1,2⟩,⟨2,2,1⟩,⟨1,0,1⟩,⟨1,2,1⟩] 2 0 = true ∧
    closed ⟨2,0,1⟩ ⟨2,2,2⟩ ⟨2,0,2⟩ ⟨2,2,2⟩ = true := by
  decide

#print axioms core
#print axioms triangleCheck
#print axioms words
end TrailResidues
