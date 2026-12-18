import OMAReductions.R_oeis_a336344_R1_H1_R1

-- Step oeis-a336344.R1.H1.R1.H3
-- Credit: @logic233-art
/-!
Specialize to n = 43 mod 144, and additionally bound the ordinary length by 13.
The five fixed low digits of t = n/2 give positive units. Restrict the odd
resolution certificate to this assignment, subsume clauses and keep only
dependencies of the empty clause. Each retained row proves a whole progression
by reconstructing polynomial quotients and checking its finite initial delays.
All data below are rechecked by the kernel.

The polynomial and resolution verifiers and the source certificate are adapted
from the merged odd case (building on JinhyeokYun, rhgndf and muhuuh).
The terminal and prepend lemmas are imported from rhgndf's reduction.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a336344.R1.H1.lean (via LTS Wiki)

namespace H3Cert
open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R1_H1_R1

structure Poly where
  c : ℕ
  b : ℕ
  a : ℕ
  deriving DecidableEq, Repr

def Poly.val (p : Poly) (t : ℕ) := p.c + p.b*t + p.a*t^2

def madd (q p r : Poly) : Poly :=
  ⟨q.c*p.c+r.c, q.c*p.b+q.b*p.c+r.b, q.c*p.a+q.b*p.b+q.a*p.c+r.a⟩

def fits (q p : Poly) : Prop := q.b*p.a+q.a*p.b=0 ∧ q.a*p.a=0
instance (q p : Poly) : Decidable (fits q p) := by unfold fits; infer_instance

theorem eval_madd (q p r : Poly) (t : ℕ) (h : fits q p) :
    (madd q p r).val t = q.val t * p.val t + r.val t := by
  obtain ⟨h₃,h₄⟩ := h
  unfold Poly.val madd
  dsimp
  symm
  linear_combination (t^3)*h₃ + (t^4)*h₄

def chain (last : Poly) : List Poly → Option (Poly × Poly)
  | [] => if 2 ≤ last.c then some (last, ⟨1,0,0⟩) else none
  | q :: qs => do
    let (a,b) ← chain last qs
    if 0 < q.c ∧ fits q a then some (madd q a b,a) else none

theorem chain_sound (last : Poly) (qs : List Poly) (n k : Poly) (t : ℕ)
    (h : chain last qs = some (n,k)) :
    0 < k.val t ∧ k.val t < n.val t ∧ Nat.gcd (n.val t) (k.val t) = 1 ∧
    cfLen (n.val t) (k.val t) = qs.length+1 := by
  induction qs generalizing n k with
  | nil =>
    simp only [chain] at h
    split at h
    next hlast =>
      cases h
      simpa [Poly.val] using terminal (last.val t) (by dsimp [Poly.val]; omega)
    next => contradiction
  | cons q qs ih =>
    cases he : chain last qs with
    | none => simp [chain,he] at h
    | some pair =>
      obtain ⟨a,b⟩ := pair
      simp only [chain,he,Bind.bind,Option.bind] at h
      split at h
      next hq =>
        cases h
        rw [eval_madd _ _ _ _ hq.2]
        have positive : 0 < q.val t := by dsimp [Poly.val]; omega
        simpa using prepend (q.val t) positive (ih _ _ he)
      next => contradiction

def sq (p : Poly) := madd p p ⟨0,0,0⟩

theorem witness (n k u v : Poly) (us vs : List Poly)
    (hu : chain u us = some (n,k)) (hv : chain v vs = some (sq n,sq k))
    (hs : fits n n ∧ fits k k) (hlen : vs.length+1=2*(us.length+1)) (hb : us.length+1 ≤ 13) (t : ℕ) :
    ∃ j, 1 ≤ j ∧ j ≤ n.val t ∧ Nat.gcd (n.val t) j = 1 ∧
      cfLen ((n.val t)^2) (j^2) = 2*cfLen (n.val t) j ∧ cfLen (n.val t) j ≤ 13 := by
  have a := chain_sound u us n k t hu
  have b := (chain_sound v vs _ _ t hv).2.2.2
  have sqval (p : Poly) (hp : fits p p) : (sq p).val t = (p.val t)^2 := by
    rw [sq, eval_madd _ _ _ _ hp]
    simp [Poly.val, pow_two]
  rw [sqval n hs.1, sqval k hs.2] at b
  exact ⟨k.val t,a.1,a.2.1.le,a.2.2.1,by rw [b,a.2.2.2,hlen], by rw [a.2.2.2]; exact hb⟩


def quotients : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel+1, n, k => if k=0 then [] else n/k :: quotients fuel k (n%k)

def interpolate : List ℕ → List ℕ → List ℕ → List Poly
  | x::xs, y::ys, z::zs =>
    let a := (z+x-2*y)/2
    ⟨x,y-x-a,a⟩ :: interpolate xs ys zs
  | _,_,_ => []

def coeffs (n k : Poly) : List Poly :=
  let sample := fun t => quotients 80 (n.val t) (k.val t)
  (interpolate (sample 0) (sample 1) (sample 2)).reverse

def accepts (n k : Poly) : Bool :=
  match coeffs n k, coeffs (sq n) (sq k) with
  | u::us, v::vs =>
    decide (chain u us.reverse = some (n,k) ∧ chain v vs.reverse = some (sq n,sq k)
      ∧ fits n n ∧ fits k k ∧ vs.length+1=2*(us.length+1) ∧ us.length+1 ≤ 13)
  | _,_ => false

def Has (n : ℕ) := ∃ j, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd n j = 1 ∧ cfLen (n^2) (j^2) = 2*cfLen n j ∧ cfLen n j ≤ 13

theorem accepted (n k : Poly) (h : accepts n k = true) (t : ℕ) : Has (n.val t) := by
  unfold accepts at h
  split at h
  · rename_i u us v vs he hf
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨hu,hv,hn,hk,hl,hb⟩
    exact witness n k u v us.reverse vs.reverse hu hv ⟨hn,hk⟩ (by simpa using hl) (by simpa using hb) t
  · contradiction

def Class (r m : ℕ) := ∀ t : ℕ, 71 ≤ r+m*t → Has (r+m*t)

structure Formula where
  a : ℕ
  b : ℕ
  d : ℤ
  deriving Inhabited

def candidate (f : Formula) (r m : ℕ) : Poly :=
  ⟨((f.a*r : ℕ)+f.d : ℤ).toNat/f.b, f.a*m/f.b, 0⟩

theorem leaf_sound (f : Formula) (r m : ℕ)
    (h : accepts ⟨r,m,0⟩ (candidate f r m) = true) : Class r m := by
  intro t _
  simpa [Poly.val] using accepted _ _ h t

inductive Tree where
  | leaf (i : ℕ)
  | delay (k : ℕ) (next : Tree)
  | split (children : List Tree)
  deriving Inhabited

def test (fs : Array Formula) : ℕ → Tree → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | _+1,.leaf i,r,m => accepts ⟨r,m,0⟩ (candidate fs[i]! r m)
  | fuel+1,.delay k c,r,m =>
    (decide (r<71) || accepts ⟨r,0,0⟩ ⟨k,0,0⟩) && test fs fuel c (r+m) m
  | fuel+1,.split cs,r,m =>
    decide (0<cs.length) && (List.finRange cs.length).all fun i =>
      test fs fuel cs[i] (r+m*i.val) (m*cs.length)

theorem sound (fs : Array Formula) (fuel : ℕ) (c : Tree) (r m : ℕ)
    (h : test fs fuel c r m = true) : Class r m := by
  induction fuel generalizing c r m with
  | zero => contradiction
  | succ fuel ih =>
    cases c with
    | leaf i => exact leaf_sound _ _ _ h
    | delay k c =>
      simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
      intro t hn
      cases t with
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero] at *
        rcases h.1 with hr | hr
        · omega
        · simpa [Poly.val] using accepted _ _ hr 0
      | succ t =>
        have e : r+m*(t+1)=r+m+m*t := by ring
        rw [e] at hn ⊢
        exact ih _ _ _ h.2 t hn
    | split cs =>
      simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
      intro t hn
      let i : Fin cs.length := ⟨t%cs.length,Nat.mod_lt _ h.1⟩
      have e : r+m*t = r+m*i.val + m*cs.length*(t/cs.length) := by
        dsimp [i]
        conv_lhs => rw [← Nat.mod_add_div t cs.length]
        ring
      rw [e] at hn ⊢
      exact ih _ _ _ (h.2 i (List.mem_finRange i)) _ hn

end H3Cert


namespace H3Cert


abbrev LocalClause (α : Type) := List (α × Bool)

def LocalClause.eval (c : LocalClause ℕ) (v : ℕ → Bool) : Bool :=
  c.any fun l => v l.1 == l.2

def digit (n p j : ℕ) := n / p^j % p
def var (p j k : ℕ) := 1024*p+32*j+k
def assignment (n i : ℕ) := decide (digit n (i/1024) ((i/32)%32)=i%32)

theorem assigned (n p j k : ℕ) (hj : j<32) (hk : k<32) :
    assignment n (var p j k) = decide (digit n p j=k) := by
  have h1 : var p j k / 1024=p := by unfold var; omega
  have h2 : var p j k / 32%32=j := by unfold var; omega
  have h3 : var p j k %32=k := by unfold var; omega
  simp [assignment,h1,h2,h3]

def domain (p j : ℕ) : LocalClause ℕ :=
  (List.range p).map fun k => (var p j k,true)

theorem domain_true {p j : ℕ} (hp : 0<p ∧ p≤32) (hj : j<32) (n : ℕ) :
    (domain p j).eval (assignment n) = true := by
  let k := digit n p j
  have hk : k<p := Nat.mod_lt _ hp.1
  simp only [domain,LocalClause.eval,List.any_map,List.any_eq_true,List.mem_range]
  exact ⟨k,hk,by simp [assigned n p j k hj (by omega),k]⟩

def bits (s p e : ℕ) : List ℕ :=
  (List.range e).map fun j => var p j (digit s p j)

theorem bits_eq {s n p e : ℕ} (hp : 0<p ∧ p≤32) (he : e≤32)
    (h : ∀ i ∈ bits s p e, assignment n i = true) :
    n ≡ s [MOD p^e] := by
  induction e with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ e ih =>
    have small := ih (by omega) (fun i hi => h i (by
      simpa [bits,List.range_succ,List.map_append,hi,bits] using
        (show i ∈ bits s p e ∨ i=var p e (digit s p e) from Or.inl hi)))
    have thisDigit := h (var p e (digit s p e)) (by simp [bits,List.range_succ])
    have hk : digit s p e<p := Nat.mod_lt _ hp.1
    rw [assigned _ _ _ _ (by omega) (by omega),decide_eq_true_eq] at thisDigit
    change n % _ = s % _
    rw [pow_succ,Nat.mod_mul,Nat.mod_mul,show n % p^e = s % p^e from small]
    exact congrArg (fun k => s%p^e+p^e*k) thisDigit

abbrev Factors := List (ℕ × ℕ)
def modulus : Factors → ℕ
  | [] => 1
  | (p,e)::fs => p^e * modulus fs

def factOK : Factors → Bool
  | [] => true
  | (p,e)::fs =>
    decide (0<p ∧ p≤32 ∧ e≤32 ∧ (p^e).Coprime (modulus fs)) && factOK fs

def atoms (s : ℕ) : Factors → List ℕ
  | [] => []
  | (p,e)::fs => bits s p e ++ atoms s fs

theorem atoms_eq (s n : ℕ) (fs : Factors) (ok : factOK fs = true)
    (h : ∀ i ∈ atoms s fs, assignment n i=true) :
    n ≡ s [MOD modulus fs] := by
  induction fs with
  | nil => simp [modulus,Nat.ModEq,Nat.mod_one]
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    simp only [factOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    change n ≡ s [MOD p^e*modulus fs]
    apply (Nat.modEq_and_modEq_iff_modEq_mul ok.1.2.2.2).mp
    exact ⟨bits_eq ⟨ok.1.1,ok.1.2.1⟩ ok.1.2.2.1 fun i hi => h i
      (by simp [atoms,hi]), ih ok.2 fun i hi => h i (by simp [atoms,hi])⟩

end H3Cert

namespace H3Cert


structure SatRow where
  s : ℕ
  fs : Factors
  tree : Tree

def SatRow.good (w : SatRow) (r m : ℕ) : Prop :=
  factOK w.fs = true ∧ w.s < modulus w.fs ∧ Class (r+m*w.s) (m*modulus w.fs)

def SatRow.check (w : SatRow) (formulas : Array Formula) (r m : ℕ) : Bool :=
  factOK w.fs && decide (w.s < modulus w.fs) &&
    test formulas 32 w.tree (r+m*w.s) (m*modulus w.fs)

def proofRows (ws : Array SatRow) (r m : ℕ) := ∀ w ∈ ws, w.good r m

theorem proofRows_of_check (ws : Array SatRow) (formulas : Array Formula) (r m : ℕ)
    (ok : ws.all (fun w => w.check formulas r m) = true) : proofRows ws r m := by
  intro w hw
  have hh := Array.all_eq_true_iff_forall_mem.mp ok w hw
  simp only [SatRow.check,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact ⟨hh.1.1,hh.1.2,sound _ _ _ _ _ hh.2⟩

theorem proofRows_append {ws vs : Array SatRow} {r m : ℕ}
    (h : proofRows ws r m) (g : proofRows vs r m) : proofRows (ws++vs) r m := by
  intro w hw
  simp only [Array.mem_append] at hw
  exact hw.elim (h w) (g w)

def SatRow.clause (w : SatRow) : LocalClause ℕ :=
  (atoms w.s w.fs).map fun i => (i,false)

theorem row_true {w : SatRow} {r m t : ℕ} (h : w.good r m) (ht : 71≤r+m*t)
    (no : ¬ Has (r+m*t)) : w.clause.eval (assignment t)=true := by
  by_contra! neg
  have ha : ∀ i ∈ atoms w.s w.fs, assignment t i=true := by
    intro i hi
    cases e : assignment t i with
    | true => rfl
    | false =>
      have contra : w.clause.eval (assignment t)=true := by
        simp only [SatRow.clause,LocalClause.eval,List.any_map,List.any_eq_true]
        exact ⟨i,hi,by simp [e]⟩
      simp_all
  have eqt := atoms_eq w.s t w.fs h.1 ha
  have ee : t = w.s + modulus w.fs*(t/modulus w.fs) := by
    change t % modulus w.fs = w.s % modulus w.fs at eqt
    rw [Nat.mod_eq_of_lt h.2.1] at eqt
    rw [←eqt,Nat.mod_add_div]
  have e : r+m*t = (r+m*w.s)+(m*modulus w.fs)*(t/modulus w.fs) := by
    conv_lhs => rw [ee]
    ring
  exact no (e ▸ h.2.2 _ (e ▸ ht))

end H3Cert

namespace H3Cert

inductive Table (α : Type) where
  | rows (xs : List α)
  | cat (cut : ℕ) (l r : Table α)
  deriving Inhabited

def Table.atD {α : Type} (d : α) : Table α → ℕ → α
  | .rows xs,i => xs[i]?.getD d
  | .cat cut l r,i => if i<cut then l.atD d i else r.atD d (i-cut)

def Table.All {α : Type} (P : α → Prop) : Table α → Prop
  | .rows xs => ∀ x ∈ xs, P x
  | .cat _ l r => l.All P ∧ r.All P

theorem Table.atD_good {α : Type} {P : α → Prop} {d : α} (hd : P d)
    (t : Table α) (hg : t.All P) (i : ℕ) : P (t.atD d i) := by
  induction t generalizing i with
  | rows xs =>
    simp only [atD]
    cases he : xs[i]? with
    | none => exact hd
    | some x => exact hg x (List.mem_of_getElem? he)
  | cat cut l r ih jh =>
    simp only [atD]
    split
    · exact ih hg.1 _
    · exact jh hg.2 _

end H3Cert

namespace H3Cert

abbrev CClause := LocalClause ℕ

structure Mask where
  pos : ℕ
  neg : ℕ
  deriving DecidableEq, Inhabited

def Mask.TrueAt (m : Mask) (v : ℕ → Bool) : Prop :=
  ∃ i, (v i=true ∧ m.pos.testBit i=true) ∨ (v i=false ∧ m.neg.testBit i=true)

def Mask.oneWay (a b : Mask) (i : ℕ) : Mask :=
  ⟨(a.pos ^^^ (2^i)) ||| b.pos, a.neg ||| (b.neg ^^^ (2^i))⟩

theorem Mask.oneWay_true {v : ℕ → Bool} {a b : Mask} (i : ℕ)
    (ha : a.TrueAt v) (hb : b.TrueAt v) : (a.oneWay b i).TrueAt v := by
  cases hv : v i with
  | false =>
    obtain ⟨j,hj|hj⟩ := ha
    · have ne : i ≠ j := by rintro rfl; simp_all
      exact ⟨j,Or.inl ⟨hj.1,by simp [oneWay,Nat.testBit_two_pow,ne,hj.2]⟩⟩
    · exact ⟨j,Or.inr ⟨hj.1,by simp [oneWay,hj.2]⟩⟩
  | true =>
    obtain ⟨j,hj|hj⟩ := hb
    · exact ⟨j,Or.inl ⟨hj.1,by simp [oneWay,hj.2]⟩⟩
    · have ne : i ≠ j := by rintro rfl; simp_all
      exact ⟨j,Or.inr ⟨hj.1,by simp [oneWay,Nat.testBit_two_pow,ne,hj.2]⟩⟩

def Mask.join (a b : Mask) : Mask :=
  let piv := a.pos &&& b.neg
  if piv=0 then b.oneWay a (b.pos &&& a.neg).log2 else a.oneWay b piv.log2

theorem Mask.join_true {v : ℕ → Bool} {a b : Mask}
    (ha : a.TrueAt v) (hb : b.TrueAt v) : (a.join b).TrueAt v := by
  unfold join
  dsimp only
  split
  · exact oneWay_true _ hb ha
  · exact oneWay_true _ ha hb

theorem Mask.empty_false (v : ℕ → Bool) : ¬ (Mask.mk 0 0).TrueAt v := by
  rintro ⟨j,h|h⟩ <;> simp at h

def Mask.fromList (encode : ℕ → ℕ) : CClause → Mask
  | [] => ⟨0,0⟩
  | (i,b)::xs =>
    let tail := fromList encode xs
    if b then ⟨2^(encode i) ||| tail.pos,tail.neg⟩ else ⟨tail.pos,2^(encode i) ||| tail.neg⟩

theorem Mask.fromList_mem {encode : ℕ → ℕ} {i : ℕ} {b : Bool} {xs : CClause}
    (h : (i,b) ∈ xs) :
    (if b then (fromList encode xs).pos else (fromList encode xs).neg).testBit (encode i)=true := by
  induction xs with
  | nil => contradiction
  | cons hd tl ih =>
    obtain ⟨j,d⟩ := hd
    rcases List.mem_cons.mp h with e|e
    · cases e
      cases b <;> simp [fromList,Nat.testBit_two_pow]
    · have hh := ih e
      cases b <;> cases d <;> simp_all [fromList]

theorem Mask.fromList_true {encode decode : ℕ → ℕ} {xs : CClause} {v : ℕ → Bool}
    (ha : xs.all (fun l => decide (decode (encode l.1)=l.1)) = true)
    (h : xs.eval v=true) : (fromList encode xs).TrueAt (fun i => v (decode i)) := by
  obtain ⟨⟨i,b⟩,hm,hv⟩ := List.any_eq_true.mp h
  have same := of_decide_eq_true (List.all_eq_true.mp ha _ hm)
  have bits := fromList_mem (encode := encode) hm
  cases b <;> simp_all [TrueAt,LocalClause.eval] <;> exact ⟨_,by aesop⟩

end H3Cert

namespace H3Cert

def Mask.top : Mask := ⟨1,1⟩

theorem Mask.top_true (v : ℕ → Bool) : top.TrueAt v := by
  refine ⟨0,?_⟩
  cases hv : v 0 <;> simp [top,hv]

def Mask.combine (get : ℕ → Mask) : List ℕ → Mask
  | [] => top
  | i::is => is.foldl (fun c j => c.join (get j)) (get i)

theorem Mask.combine_true {v : ℕ → Bool} (get : ℕ → Mask) (hs : List ℕ)
    (h : ∀ j, (get j).TrueAt v) : (combine get hs).TrueAt v := by
  cases hs with
  | nil => exact top_true v
  | cons i is =>
    have ind (js : List ℕ) (m : Mask) (hm : m.TrueAt v) :
        (js.foldl (fun c j => c.join (get j)) m).TrueAt v := by
      induction js generalizing m with
      | nil => exact hm
      | cons j js ih => exact ih _ (join_true hm (h j))
    exact ind is _ (h _)

structure Graph where
  initial : ℕ → Option Mask
  checkpoint : ℕ → Option Mask
  parents : ℕ → List ℕ

def Graph.select (g : Graph) (i : ℕ) (alt : Mask) : Mask :=
  match g.initial i with
  | some c => c
  | none => (g.checkpoint i).getD alt

def Graph.read (g : Graph) : ℕ → ℕ → Mask
  | 0,i => g.select i Mask.top
  | f+1,i => g.select i (Mask.combine (fun j => if j < i then g.read f j else Mask.top) (g.parents i))

def Graph.rebuild (g : Graph) (fuel i : ℕ) : Mask :=
  Mask.combine (fun j => if j < i then g.read fuel j else Mask.top) (g.parents i)

theorem Graph.sound (g : Graph) (v : ℕ → Bool) (depth : ℕ)
    (hi : ∀ i c, g.initial i=some c → c.TrueAt v)
    (hc : ∀ i c, g.checkpoint i=some c → g.rebuild depth i=c)
    (i fuel : ℕ) : (g.read fuel i).TrueAt v := by
  revert fuel
  refine Nat.strong_induction_on i ?_
  · intro i ih fuel
    have trusted (f : ℕ) : (g.rebuild f i).TrueAt v := by
      apply Mask.combine_true
      intro j
      split
      · exact ih _ ‹_› _
      · exact Mask.top_true _
    have sel (alt : Mask) (h : alt.TrueAt v) : (g.select i alt).TrueAt v := by
      unfold select
      cases h0 : g.initial i with
      | some c => exact hi _ _ h0
      | none =>
        cases h1 : g.checkpoint i with
        | some c => exact hc _ _ h1 ▸ trusted depth
        | none => exact h
    cases fuel with
    | zero => exact sel _ (Mask.top_true _)
    | succ f => exact sel _ (trusted f)

def Table.Indexed {α : Type} (P : ℕ → α → Prop) : ℕ → Table α → Prop
  | start,.rows xs => ∀ i a, xs[i]?=some a → P (start+i) a
  | start,.cat k l r => l.Indexed P start ∧ r.Indexed P (start+k)

theorem Table.atD_indexed {α : Type} {P : ℕ → α → Prop} {d : α} (hd : ∀ i, P i d)
    (t : Table α) (start i : ℕ) (hg : t.Indexed P start) : P (start+i) (t.atD d i) := by
  induction t generalizing i start with
  | rows xs =>
    simp only [atD]
    cases he : xs[i]? with
    | none => exact hd _
    | some x => exact hg i x he
  | cat k l r ih jh =>
    simp only [atD]
    split
    · exact ih start i hg.1
    · simpa only [show start+k+(i-k)=start+i by omega] using jh (start+k) (i-k) hg.2

def Table.scan {α : Type} (f : ℕ → α → Bool) : ℕ → List α → Bool
  | _,[] => true
  | i,a::as => f i a && scan f (i+1) as

theorem Table.scanned {α : Type} (f : ℕ → α → Bool) (start : ℕ) (xs : List α)
    (h : scan f start xs=true) : (Table.rows xs).Indexed (fun i a => f i a=true) start := by
  induction xs generalizing start with
  | nil => simp [Indexed]
  | cons x xs ih =>
    rw [scan,Bool.and_eq_true] at h
    intro i a ha
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at ha
      simpa [ha] using h.1
    | succ i =>
      have v := ih (start+1) h.2 i a (by simpa using ha)
      simpa only [show start+1+i=start+(i+1) by omega] using v

end H3Cert

namespace H3Cert

def splitRow (fs : Table Factors) (n : ℕ) : SatRow :=
  let f := n % 2048
  let i := (n / 2048) % 2048
  let v := n / 4194304
  let h := v%4
  let data := v/4
  let tree := Tree.leaf i
  if h=0 then ⟨data,fs.atD [] f,tree⟩
  else if h=1 then ⟨data/256,fs.atD [] f,.delay (data%256) tree⟩
  else ⟨data/65536,fs.atD [] f,.delay (data%256) (.delay ((data/256)%256) tree)⟩

def dense (v : ℕ) := match v/1024 with
  | 2 => ((v/32)%32)*2+v%32
  | 3 => 28+((v/32)%32)*3+v%32
  | 5 => 55+((v/32)%32)*5+v%32
  | 7 => 80+((v/32)%32)*7+v%32
  | 11 => 108+((v/32)%32)*11+v%32
  | 13 => 141+((v/32)%32)*13+v%32
  | 17 => 180+((v/32)%32)*17+v%32
  | _ => 0

def original (v : ℕ) :=
  let rev := fun (p n : ℕ) => var p (n/p) (n%p)
  if v < 28 then rev 2 v else if v < 55 then rev 3 (v-28)
  else if v < 80 then rev 5 (v-55) else if v < 108 then rev 7 (v-80)
  else if v < 141 then rev 11 (v-108) else if v < 180 then rev 13 (v-141)
  else rev 17 (v-180)

def aligned (xs : CClause) := xs.all fun l => decide (original (dense l.1)=l.1)

def translate (xs : CClause) : Mask := Mask.fromList dense xs

def rowTest (f : Table Factors) (forms : Array Formula) (r m x : ℕ) : Bool :=
  let w := splitRow f x
  w.check forms r m && aligned w.clause

theorem rowTest_true (f : Table Factors) (forms : Array Formula) (r m x t : ℕ)
    (h : rowTest f forms r m x = true) (ht : 71≤r+m*t) (no : ¬ Has (r+m*t)) :
    (translate (splitRow f x).clause).TrueAt (fun j => assignment t (original j)) := by
  let w := splitRow f x
  have hh : w.check forms r m=true ∧ aligned w.clause=true := by simpa only [rowTest,Bool.and_eq_true] using h
  have ok : w.good r m := by
    have chk := hh.1
    simp only [SatRow.check,Bool.and_eq_true,decide_eq_true_eq] at chk
    exact ⟨chk.1.1,chk.1.2,sound _ _ _ _ _ chk.2⟩
  exact Mask.fromList_true hh.2 (row_true ok ht no)

def domainTest (pe : ℕ × ℕ) := decide (0<pe.1 ∧ pe.1≤32 ∧ pe.2<32) && aligned (domain pe.1 pe.2)

theorem domainTest_true (pe : ℕ × ℕ) (t : ℕ) (h : domainTest pe = true) :
    (translate (domain pe.1 pe.2)).TrueAt (fun j => assignment t (original j)) := by
  simp only [domainTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h1,h2⟩ := h
  obtain ⟨ha,hb,hc⟩ := h1
  exact Mask.fromList_true h2 (domain_true ⟨ha,hb⟩ hc t)

def firstMasks (dom : Table (ℕ × ℕ)) (factors : Table Factors) (rows : Table ℕ)
    (ds ns fallbackRow i : ℕ) : Option Mask :=
  if i=0 then none else if i ≤ ds then
    let d := dom.atD (2,0) (i-1)
    some (translate (domain d.1 d.2))
  else if i ≤ ds+ns then
    some (translate (splitRow factors (rows.atD fallbackRow (i-ds-1))).clause)
  else none

theorem firstMasks_true (dom : Table (ℕ × ℕ)) (factors : Table Factors) (rows : Table ℕ)
    (forms : Array Formula) (ds ns fallbackRow r m t : ℕ) (ht : 71≤r+m*t) (no : ¬ Has (r+m*t))
    (doms : dom.All (fun d => domainTest d=true)) (rowOk : rows.All (fun x => rowTest factors forms r m x=true))
    (fallback : rowTest factors forms r m fallbackRow=true)
    (i : ℕ) (c : Mask) (h : firstMasks dom factors rows ds ns fallbackRow i=some c) :
    c.TrueAt (fun j => assignment t (original j)) := by
  unfold firstMasks at h
  split at h
  · contradiction
  · split at h
    · cases h
      apply domainTest_true
      exact Table.atD_good (P := fun d => domainTest d=true) (by decide +kernel : domainTest (2,0)=true) _ doms _
    · split at h
      · cases h
        exact rowTest_true _ _ _ _ _ _ (Table.atD_good (P := fun x => rowTest factors forms r m x=true) fallback _ rowOk _) ht no
      · contradiction

end H3Cert

namespace H3Cert
theorem checked_rows {P : ℕ → Bool} {xs : List ℕ} (h : xs.all P=true) :
    (Table.rows xs).All (fun x => P x=true) := List.all_eq_true.mp h

end H3Cert

namespace H3Cert

def Table.map {α β : Type} (f : α → β) : Table α → Table β
  | .rows xs => .rows (xs.map f)
  | .cat k l r => .cat k (l.map f) (r.map f)

def exponents : List ℕ → ℕ → Factors
  | [],_ => []
  | p::ps,k =>
    let e := k%16
    let rest := exponents ps (k/16)
    if e=0 then rest else (p,e)::rest

end H3Cert


namespace H3Cert

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j+1, x => if x=0 then [] else (x%8192) :: unpack j (x/8192)

-- Checkpoint words have two 180-bit masks and a base-8192 list of parents.
def decode (x : ℕ) : Mask := ⟨x%(2^180), (x/2^180)%(2^180)⟩

def mkGraph (initial : ℕ → Option Mask) (base : ℕ) (records : Table ℕ) : Graph where
  initial := initial
  parents i := unpack 32 ((records.atD 0 (i-(base+1)))/2^360)
  checkpoint i := if i ≤ base then none else
    let x := records.atD 0 (i-(base+1))
    if x=0 then none else some (decode x)

def verifies (g : Graph) (i w : ℕ) : Bool :=
  if w=0 then true else decide (g.rebuild 0 i=decode w)

theorem verified (initial : ℕ → Option Mask) (base : ℕ) (records : Table ℕ)
    (h : records.Indexed (fun i x => verifies (mkGraph initial base records) i x=true) (base+1)) :
    ∀ i c, (mkGraph initial base records).checkpoint i=some c →
      (mkGraph initial base records).rebuild 0 i=c := by
  intro i c hh
  let g := mkGraph initial base records
  change (if i ≤ base then none else
    let x := records.atD 0 (i-(base+1))
    if x=0 then none else some (decode x))=some c at hh
  split at hh
  · contradiction
  · have ev := Table.atD_indexed
        (P := fun j x => verifies g j x=true)
        (d := 0) (fun _ => rfl) _ _ (i-(base+1)) h
    rw [show base+1+(i-(base+1))=i by omega] at ev
    dsimp only at hh
    split at hh
    · contradiction
    · rename_i ne
      cases hh
      simpa only [verifies,if_neg ne,decide_eq_true_eq] using ev

end H3Cert

namespace Odd43
open H3Cert

private def fs : Array Formula := #[⟨0,1,5⟩,⟨0,1,10⟩,⟨1,5,1⟩,⟨0,1,14⟩,⟨0,1,7⟩,⟨1,7,1⟩,⟨0,1,16⟩,⟨3,5,1⟩,⟨0,1,20⟩,⟨1,2,3⟩,⟨0,1,22⟩,⟨0,1,11⟩,⟨1,11,1⟩,⟨1,5,-5⟩,⟨1,1,-5⟩,⟨1,5,5⟩,⟨1,1,-8⟩,⟨3,5,2⟩,⟨0,1,28⟩,⟨4,7,1⟩,⟨0,1,30⟩,⟨5,7,1⟩,⟨2,5,-5⟩,⟨1,5,-10⟩,⟨1,1,-10⟩,⟨2,5,5⟩,⟨0,1,32⟩,⟨3,7,-2⟩,⟨0,1,36⟩,⟨1,7,-7⟩,⟨1,7,7⟩,⟨3,11,1⟩,⟨3,5,5⟩,⟨4,7,2⟩,⟨0,1,40⟩,⟨0,1,21⟩,⟨0,1,42⟩,⟨0,1,44⟩,⟨2,5,-10⟩,⟨1,2,5⟩,⟨1,2,-5⟩,⟨1,10,5⟩,⟨0,1,50⟩,⟨0,1,25⟩,⟨1,5,3⟩,⟨1,7,-14⟩,⟨2,7,7⟩,⟨2,7,-7⟩,⟨1,7,14⟩,⟨3,11,2⟩,⟨0,1,54⟩,⟨0,1,27⟩,⟨3,5,10⟩,⟨0,1,56⟩,⟨4,7,4⟩,⟨3,7,-6⟩,⟨2,5,-20⟩,⟨0,1,64⟩,⟨3,7,-7⟩,⟨0,1,66⟩,⟨0,1,33⟩,⟨1,15,5⟩,⟨3,5,15⟩,⟨0,1,70⟩,⟨0,1,35⟩,⟨5,7,-5⟩,⟨1,11,-11⟩,⟨1,11,11⟩,⟨1,5,6⟩,⟨2,7,14⟩,⟨2,7,-14⟩,⟨4,7,-7⟩,⟨4,7,7⟩,⟨1,2,7⟩,⟨1,14,7⟩,⟨1,14,-7⟩,⟨1,1,-18⟩,⟨3,10,-5⟩,⟨3,10,5⟩,⟨4,7,8⟩,⟨4,7,-8⟩,⟨0,1,80⟩,⟨7,11,-2⟩,⟨7,11,2⟩,⟨5,7,-7⟩,⟨5,7,7⟩,⟨0,1,84⟩,⟨0,1,88⟩,⟨8,11,-2⟩,⟨1,4,5⟩,⟨1,5,20⟩,⟨0,1,90⟩,⟨0,1,45⟩,⟨3,7,-14⟩,⟨1,3,-10⟩,⟨1,15,-10⟩,⟨0,1,96⟩,⟨5,7,-10⟩,⟨0,1,100⟩,⟨4,9,8⟩,⟨2,11,11⟩,⟨1,11,-22⟩,⟨2,11,-11⟩,⟨1,11,22⟩,⟨2,5,6⟩,⟨4,7,14⟩,⟨5,24,1⟩,⟨0,1,108⟩,⟨0,1,55⟩,⟨0,1,110⟩,⟨3,7,21⟩,⟨3,7,-21⟩,⟨0,1,112⟩,⟨2,7,-8⟩,⟨5,7,-14⟩,⟨0,1,120⟩,⟨5,27,1⟩,⟨0,1,63⟩,⟨0,1,126⟩,⟨3,11,11⟩,⟨3,11,-11⟩,⟨5,9,10⟩,⟨0,1,132⟩,⟨2,3,16⟩,⟨0,1,140⟩,⟨0,1,144⟩,⟨4,7,3⟩,⟨4,11,-11⟩,⟨4,11,11⟩,⟨2,11,-22⟩,⟨2,11,22⟩,⟨1,2,11⟩,⟨1,22,11⟩,⟨1,22,-11⟩,⟨0,1,77⟩,⟨3,7,-42⟩,⟨3,7,42⟩,⟨0,1,160⟩,⟨2,11,-3⟩,⟨0,1,168⟩,⟨3,35,2⟩,⟨3,11,22⟩,⟨3,11,-22⟩,⟨2,5,-40⟩,⟨1,40,5⟩,⟨0,1,180⟩,⟨6,7,-28⟩,⟨5,7,35⟩,⟨2,3,-20⟩,⟨0,1,192⟩,⟨0,1,99⟩,⟨0,1,198⟩,⟨0,1,200⟩,⟨8,11,11⟩,⟨8,11,-11⟩,⟨2,11,-44⟩,⟨4,11,22⟩,⟨2,11,44⟩,⟨4,7,56⟩,⟨4,7,-56⟩,⟨0,1,105⟩,⟨0,1,210⟩,⟨9,11,11⟩,⟨9,11,-11⟩,⟨3,11,-33⟩,⟨1,33,11⟩,⟨3,11,33⟩,⟨0,1,220⟩,⟨0,1,224⟩,⟨5,11,22⟩,⟨8,21,4⟩,⟨0,1,252⟩,⟨3,7,-28⟩,⟨1,5,14⟩,⟨0,1,264⟩,⟨1,3,20⟩,⟨0,1,270⟩,⟨0,1,135⟩,⟨1,5,9⟩,⟨1,7,-42⟩,⟨7,11,-22⟩,⟨0,1,280⟩,⟨0,1,288⟩,⟨8,11,-22⟩,⟨1,11,44⟩,⟨4,11,-44⟩,⟨1,44,-11⟩,⟨6,35,3⟩,⟨0,1,308⟩,⟨6,11,33⟩,⟨3,11,66⟩,⟨3,11,-66⟩,⟨4,7,-5⟩,⟨0,1,165⟩,⟨0,1,330⟩,⟨5,7,28⟩,⟨5,7,-28⟩,⟨0,1,336⟩,⟨5,7,-8⟩,⟨0,1,189⟩,⟨0,1,378⟩,⟨4,7,24⟩,⟨8,11,-44⟩,⟨4,11,-88⟩,⟨0,1,420⟩,⟨0,1,432⟩,⟨4,7,10⟩,⟨1,3,-28⟩,⟨3,5,14⟩,⟨0,1,231⟩,⟨0,1,480⟩,⟨0,1,504⟩,⟨1,55,-22⟩,⟨0,1,528⟩,⟨3,8,15⟩,⟨2,3,40⟩,⟨0,1,540⟩,⟨2,5,-18⟩,⟨0,1,560⟩,⟨0,1,576⟩,⟨8,11,-88⟩,⟨0,1,616⟩,⟨4,7,20⟩,⟨1,7,20⟩,⟨0,1,315⟩,⟨0,1,720⟩,⟨7,11,154⟩,⟨2,5,-36⟩,⟨1,4,21⟩,⟨0,1,770⟩,⟨7,11,44⟩,⟨7,11,-44⟩,⟨8,11,-176⟩,⟨1,2,35⟩,⟨0,1,840⟩,⟨1,1,-90⟩,⟨0,1,880⟩,⟨4,7,40⟩,⟨4,7,-40⟩,⟨0,1,1008⟩,⟨0,1,1056⟩,⟨0,1,1080⟩,⟨1,5,-36⟩,⟨0,1,1120⟩,⟨4,11,-176⟩,⟨1,2,45⟩,⟨1,3,56⟩,⟨1,5,-42⟩,⟨0,1,1512⟩,⟨1,1,-140⟩,⟨0,1,945⟩,⟨0,1,1890⟩,⟨0,1,2016⟩,⟨1,6,35⟩,⟨9,35,36⟩,⟨2,5,-84⟩,⟨0,1,3024⟩,⟨1,7,60⟩,⟨1,3,-112⟩,⟨3,35,36⟩,⟨0,1,5040⟩,⟨0,1,6048⟩,⟨4,7,360⟩,⟨4,5,-504⟩]
private def powers : Table ℕ := (.cat 88 (.cat 44 (.cat 22 (.cat 11 (.rows [512,8192,6,528,514,50,131072,768,7,529,8194]) (.rows [544,8448,769,8,8209,66,12288,131088,784,8195,516])) (.cat 11 (.rows [8224,131074,770,1024,560,12289,131089,96,785,8196,8225]) (.rows [771,10,12304,131104,800,8704,196608,561,12290,97,786]))) (.cat 22 (.cat 11 (.rows [8197,518,135169,12544,8226,131076,772,576,12305,801,40]) (.rows [8705,1026,69,196609,562,12291,294,98,131584,12320,8198])) (.cat 11 (.rows [12545,548,352,8256,196624,577,131106,41,8706,70,8242]) (.rows [196610,139264,12321,520,131121,8228,8721,196625,774,578,12307])))) (.cat 44 (.cat 22 (.cat 11 (.rows [12800,803,42,131136,1028,196611,12293,8736,196640,131586,8200]) (.rows [196865,8229,8258,12308,12801,131108,804,608,12337,200705,8708])) (.cat 11 (.rows [72,196612,8737,139266,196641,8962,131616,12548,8230,8455,8288]) (.rows [8245,196613,8738,102,8963,12324,12817,139296,552,8260,197121]))) (.cat 22 (.cat 11 (.rows [131110,806,610,8710,74,196614,139268,8964,8768,582,204801]) (.rows [611,12340,139776,200708,196615,13058,8740,865,131590,8965,8262])) (.cat 11 (.rows [131112,612,8712,196616,866,12327,12849,8292,13060,8800,8264]) (.rows [13090,8772,12851,8294,9012,12330,8788,8774,8296,9061,12901])))))
private def fac := powers.map (exponents [2,3,5,7,11,13,17])
private def dm : Table (ℕ × ℕ) := (.cat 11 (.rows [(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,2),(3,3),(3,4),(3,5)]) (.rows [(5,0),(5,1),(5,2),(5,3),(7,0),(7,1),(7,2),(11,0),(11,1),(11,2)]))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem domains : dm.All (fun d => domainTest d=true) := by
  repeat' first | apply And.intro | exact List.all_eq_true.mp (by decide +kernel : _)
private def rs0 : Table ℕ := (.cat 25 (.cat 13 (.cat 7 (.rows [0x8000000,0x6000800,0x5000000,0x400400800,0xe000000,0x181900801000,0x600401801]) (.rows [0x23002001,0x4002001,0x21002001,0x1b002001,0x29002001,0x500401801])) (.cat 6 (.rows [0x30250d802801,0xd003002,0x241f11803803,0x900404004,0x5d1c404805,0x53005006]) (.rows [0x5b005006,0x5e005806,0x32005806,0x5a005006,0x48005806,0x23005806]))) (.cat 13 (.cat 7 (.rows [0x900405006,0x67005006,0x22005006,0x5c005806,0x50005006,0x58005806,0xa00405006]) (.rows [0x6005806,0x64005006,0x2e005806,0x44005806,0x2d005006,0x3a005006])) (.cat 6 (.rows [0x39005806,0x6a005006,0x2b005806,0x41005806,0x780d20806006,0x1100406807]) (.rows [0x1a0700807007,0x6b4009807807,0x202600807807,0x390608807807,0x750d22807807,0x660607807807]))))
private def rs1 : Table ℕ := (.cat 25 (.cat 13 (.cat 7 (.rows [0x1600406807,0x4409407007,0x2a0b03807807,0x3d13408008,0x6506408008,0x3507408008,0x2d0316808809]) (.rows [0xf0d00808809,0x5d00900a,0xd0040900a,0x4d00900a,0x5900900a,0x6900900a])) (.cat 6 (.rows [0x7900900a,0x1d00900a,0x41090680980a,0x1500a00b,0x30040a00b,0xf3060880a80c]) (.rows [0x7f080b80b00d,0x1b0b0080b00d,0x251140b80d,0xf72940b80d,0x2b00c00d,0x2f080680c80d]))) (.cat 13 (.cat 7 (.rows [0xc900c00d,0x7100c00d,0xc500d00e,0x9500d00e,0xb70540d80f,0x8100e010,0x3900e010]) (.rows [0xa40540e811,0x490840e811,0xb2080b80f011,0xea0d0f80f011,0x1370940e811,0x1530340e811])) (.cat 6 (.rows [0x14c080980f011,0xe31f0680f011,0x3100080f011,0x1f0040e811,0x3030080f812,0x14707410013]) (.rows [0x13509410814,0x155011015,0xad011015,0x125011015,0x35011015,0x9c011816]))))
private def rs2 : Table ℕ := (.cat 25 (.cat 13 (.cat 7 (.rows [0xe4012016,0x27011816,0x151012817,0x19012817,0xed012817,0x131012817,0x35012817]) (.rows [0x13d012817,0x111012817,0x59012817,0x1a9012817,0x161012817,0xfd012817])) (.cat 6 (.rows [0xa5012817,0x1500412817,0x135012817,0x1510717813018,0x190700814018,0x1e511413818]) (.rows [0x1812e414018,0x7d2b07813818,0xed0907814818,0x178015819,0xfb015019,0x1f5015019]))) (.cat 13 (.cat 7 (.rows [0x8a1c1481601a,0x2d1641681b,0xf10d41701b,0x129050881781b,0x1610641681b,0x16f2541701b,0x2952041781b]) (.rows [0x1a7060981781b,0x17d0d0a81801b,0x8f0a1081701b,0xc71b1081801b,0x2790541781b,0x10d050981701b])) (.cat 6 (.rows [0x3b1b41681b,0x1df100681801b,0xb1100381881c,0x1fb052681881c,0x9c01981d,0x16201901d]) (.rows [0xc001901d,0x10801901d,0x19801901d,0x1e001901d,0x1aa01901d,0x15901901d]))))
private def rs3 : Table ℕ := (.cat 25 (.cat 13 (.cat 7 (.rows [0x1e901981d,0x1e01981d,0x28b01981d,0x1b301981d,0x2af2941a01e,0x23d01a81f,0x1cd01a81f]) (.rows [0x8d01a81f,0x1fd01a81f,0x150041a81f,0x1c501a81f,0xa501a81f,0xc501a81f])) (.cat 6 (.rows [0x17501a81f,0x450b0381b01f,0x1a11a41b820,0x255110d81c021,0xc5171181c021,0x3d501c822]) (.rows [0x2250b41d023,0x1f201d824,0x29d01d824,0x18f01d824,0x10801e024,0xc0041e024]))) (.cat 13 (.cat 7 (.rows [0x39901d824,0x3001e024,0x34801d824,0x40e01d824,0x40501d824,0x2701e024,0x27001d824]) (.rows [0x5401e024,0x2e501d824,0x3fc01d824,0xc03d2681f025,0xc1d0081e825,0x228100981e825])) (.cat 6 (.rows [0x2e7020026,0x42c020026,0x41b020026,0x1a020026,0x1f2020026,0x1f501f826]) (.rows [0x418020026,0x1eb01f826,0xc101f826,0x12020026,0x288020026,0xe2020026]))))
private def rs4 : Table ℕ := (.cat 25 (.cat 13 (.cat 7 (.rows [0x475020026,0x19a020026,0x3c020026,0x26201f826,0x2cc020026,0x32a01f826,0x28b0b420826]) (.rows [0x38501f826,0x2570d421027,0x100300821827,0x1020503821827,0x17b0d0a821827,0x14f3e06821827])) (.cat 6 (.rows [0x241050d821827,0x46706421027,0x260806821827,0x375061b821827,0x11805421027,0xb51a0a821827]) (.rows [0x4710421027,0x52205421027,0x43017421027,0xcb110d821827,0x3a106421027,0x2360707821827]))) (.cat 13 (.cat 7 (.rows [0x50c1315821827,0xaa2009821827,0x380080d821027,0x3f90f08821027,0x19c0311821827,0x4eb1709821827,0x28e0c03821827]) (.rows [0xdb14422028,0x4fd0d422829,0x4c503423029,0x53505423829,0x1d11a03823829,0x1450c11824029])) (.cat 6 (.rows [0xb90908823829,0x3ad0b424029,0x4711d423029,0x4050a424829,0x4c908424829,0x1990a08825029]) (.rows [0x1100425829,0x25d0305825029,0x81200a825829,0x9d0826825029,0x51905425829,0x4b4142602a]))))
private def rs5 : Table ℕ := (.cat 25 (.cat 13 (.cat 7 (.rows [0x11102602a,0x33f02602a,0x32d02602a,0x30042602a,0x55b02602a,0xb702602a,0x4e90d0382682b]) (.rows [0x2cd0342702b,0x3dd0542782c,0x495091b82802c,0x3a50342782c,0x2d5190c82802c,0x37d1f0682802c])) (.cat 6 (.rows [0x11d02882d,0x50502882d,0x51502882d,0x2ff1f0682982e,0x249060882902e,0x2e30542902e]) (.rows [0x1ed1342a02f,0x3440942a02f,0x960342a02f,0x6690a0882a82f,0x30902b030,0xa502b030]))) (.cat 13 (.cat 7 (.rows [0x1c502b030,0x41502b831,0x27502b831,0x3e502b831,0x1f502b831,0x59502b831,0x1e5261182c031]) (.rows [0x650d0682c832,0x32d1c42c832,0x7a51142d032,0x29d02d833,0x2d302e033,0x6f002e033])) (.cat 6 (.rows [0x2ee02e033,0x3c602e033,0x20402e033,0x24c02e033,0x1b302d833,0x3e102d833]) (.rows [0x6e70942e834,0x1b302f035,0x3bd0942f835,0x645030036,0xa5030036,0x24908430837]))))
private def rs6 : Table ℕ := (.cat 25 (.cat 13 (.cat 7 (.rows [0x7d1031038,0xa50d431839,0x52d0643203a,0x890643283a,0x2db1f0683203a,0x8870543303a,0xf7062983303a]) (.rows [0x9790843303a,0x1e9100583303a,0x6fb151b83383a,0x283050883203a,0x9f1c0383383a,0x1b0043283a])) (.cat 6 (.rows [0x2f1130383383a,0x89d080583303a,0x38b071183383a,0x8c90843203a,0x6e51d3883303a,0x5010943203a]) (.rows [0x31d080983383a,0x85b0343303a,0x215110583203a,0x31061983303a,0x5f3080683383a,0x1bd060783383a]))) (.cat 13 (.cat 7 (.rows [0x59b062883383a,0x871090e83383a,0x111071983403b,0xa3d0643483c,0xa51c0d83503d,0x52503583e,0x5a803603f]) (.rows [0x4903603f,0x55d03683f,0x3e603603f,0x30503603f,0x89603603f,0xabc03683f])) (.cat 6 (.rows [0x7b503683f,0xa5803683f,0x1c003603f,0xb1614437840,0x8df1e437840,0x7261b05837040]) (.rows [0x6d038041,0x955038041,0x5ed038041,0x1552011838841,0x85505438841,0x11b05439042]))))
private def rs7 : Table ℕ := (.cat 25 (.cat 13 (.cat 7 (.rows [0x9950c439042,0x29d039843,0x20d039843,0x15420083a044,0xca203a845,0x7fe03a845,0xd6803a845]) (.rows [0x80703a845,0xc0903b045,0xd9503a845,0x5d111c83c046,0x4bf031383c046,0x1651f0383b846])) (.cat 6 (.rows [0x5a6050383c046,0xe280343b846,0x3d8130783b846,0x7f80343c046,0x24c0a1183c046,0x47d0343c046]) (.rows [0x7530843c046,0x9c6031883b846,0xf330843c847,0xff903d048,0x8103d048,0x27903d048]))) (.cat 13 (.cat 7 (.rows [0x32d03d048,0xbc103d048,0x9152443d849,0x6d50b1383d849,0x78503e04a,0x27103e04a,0x108103e04a]) (.rows [0xda503e04a,0x10c503e04a,0xb4503e04a,0x124d03e04a,0xf6503e04a,0x32d03e84b])) (.cat 6 (.rows [0x6f9310883f04c,0x10850a43f84d,0x5b10a0d84004d,0x12690344084d,0x73d081384084d,0x9210344104d]) (.rows [0xc650c44004d,0xe490844004d,0x8451a0683f84d,0x10dd0344004d,0x5850744104d,0x141060384184d]))))
private def rs8 : Table ℕ := (.cat 25 (.cat 13 (.cat 7 (.rows [0x9d12f0684204d,0x123d1f44284d,0x10d080984084d,0x102d2344084d,0xa29090784204d,0x113704304e,0x144704304e]) (.rows [0x9f104304e,0x2ab04304e,0x10bf1144384f,0x861140b84404f,0xbd31f0884404f,0xf55044850])) (.cat 6 (.rows [0xf85044850,0xad71317845051,0x1185045852,0x6d5045852,0x1b5d045852,0x645045852]) (.rows [0x46515446053,0x1b6f0d447054,0x189903446854,0xe8b03447054,0x126d131c847855,0x1a151f0d848055]))) (.cat 13 (.cat 7 (.rows [0x6f9048856,0x1f4d048856,0x15d505449057,0x2721f18849858,0x4b01d09849858,0x13ba083a849858,0x91504a059]) (.rows [0x121504a85a,0xb7904b05b,0x12c004b85b,0x205b04b05b,0xf9604b85b,0x9c504c05c])) (.cat 6 (.rows [0x144d1044c85d,0x13450544c85d,0x4d5071d84d05d,0x1b2d051a84d85d,0x28ed1744e05d,0xe1d0c1f84d85d]) (.rows [0x26d130784e85d,0x1ad50644e85d,0x26dd1144d85d,0x28dd2044f05e,0x1b50d0c84f85e,0xc6d100a84f85e]))))
private def rs9 : Table ℕ := (.cat 25 (.cat 13 (.cat 7 (.rows [0x99305085f,0x5a305005f,0x36c05005f,0x7da05085f,0x27ea05085f,0x9f605085f,0x253505005f]) (.rows [0xace05005f,0x91505085f,0x12305085f,0x20b505085f,0x9420711852060,0x13b30d08851060])) (.cat 6 (.rows [0x1861109852860,0x1231008851860,0x20d90708853060,0x68d0a10853060,0xa6b0910851860,0xa0d053861]) (.rows [0x13d1053861,0x22a9053861,0x1975054062,0x17ff09454863,0x14e519455064,0x22ad20455064]))) (.cat 13 (.cat 7 (.rows [0x140d055865,0x3d65055865,0x11cd055865,0x1500455865,0x340503456066,0x1379056867,0x12a5057068]) (.rows [0x2385057068,0x4035057068,0x4395057068,0x188d0910857869,0x7e305806a,0x15ea05886a])) (.cat 6 (.rows [0x3dd105806a,0x3cf05806a,0x375905886a,0x17b505806a,0x2dff05886a,0xb5e05886a]) (.rows [0x42bd0d0785906a,0x1f9e05806a,0xdcb05986b,0xc911f2685a06c,0xb4d05a86d,0x3aed05a86d]))))
private def rs10 : Table ℕ := (.cat 25 (.cat 13 (.cat 7 (.rows [0x300d05a86d,0x21d505b06e,0x795200385b86f,0x4d050f1f85c06f,0x3ff50645c86f,0x39150345c86f,0x1815061c85c06f]) (.rows [0x9a50c0d85c06f,0xdc50345d06f,0x33950e0585c06f,0x42b5034385c06f,0x39510d45d870,0xab505e071])) (.cat 6 (.rows [0x3b25191385e872,0x16050d2485f072,0x52590845f872,0x4b630845f072,0x39d4111860073,0xb9d060874]) (.rows [0x5733061074,0x67e6061074,0x5e750a461875,0x49050d461875,0x30509462075,0x3075062876]))) (.cat 13 (.cat 7 (.rows [0x2925062876,0x71d062876,0x62fd0d03863077,0xb28063878,0x437a064078,0x296d064879,0x98a5072286507a]) (.rows [0x2105030686507a,0x60452f46587a,0x3705071f86507a,0x65c51346587a,0xa28106607b,0x5dbd06687c])) (.cat 6 (.rows [0x647d2446707d,0x1f950946707d,0x3b25051386787e,0x57ab0346807f,0x5061068880,0x901e068880]) (.rows [0x73f5069081,0x6705069081,0x77e5069882,0x8190846a083,0x4d2506a884,0x1f951f0986b885]))))
private def rs11 : Table ℕ := (.cat 25 (.cat 13 (.cat 7 (.rows [0x3bb506b085,0x1168506b085,0x7eed06b085,0xa3c51d2086b885,0xc85506b085,0xf6e106c086,0xd58d1046c886]) (.rows [0x56fd06c086,0xc44106c086,0x131d06d087,0x120ad06d087,0x3edd06d087,0xb5a506d087])) (.cat 6 (.rows [0xb1d506d888,0x10965130786e089,0x136d506e88a,0x1431506e88a,0xa6e5290686f08b,0x167b50346f88b]) (.rows [0x9f7207008c,0x8ce207008c,0xd03507088d,0xac3507088d,0x770b062587108e,0x20c9d07188f]))) (.cat 13 (.cat 7 (.rows [0x19650747188f,0x1658d05472090,0x20aed0b472090,0xf3d7072891,0xd7e515473892,0x7c7517473092,0xe5a50705874093]) (.rows [0x2197908474894,0x3af515474894,0x127ad075095,0x1e975075095,0xb72d075095,0x14a69075896])) (.cat 6 (.rows [0x76a5076097,0x24735076898,0x22c9d077098,0x1217d077899,0x4342507809a,0xf82507809a]) (.rows [0x1b88507889b,0x1be6d2e47909b,0x2ac1507889b,0x13fdd07889b,0x4231507989c,0x1dd25030787a09d]))))
private def rs12 : Table ℕ := (.cat 12 (.cat 6 (.rows [0x17f251747a89e,0x1d895090a87b09f,0x3d1b507b8a0,0x3bce507c0a1,0x489a507c0a1,0x2ab8507c0a1]) (.rows [0x35edd0d0387c8a2,0xc2f2507d0a3,0x23efe07d8a3,0xc097507e0a4,0x7db4d081087e8a5,0xcb9851147f0a6])) (.cat 6 (.rows [0xbe4e507f8a7,0x20396d0800a8,0x56b50800a8,0x121ba5294808a9,0xec415051f8810aa,0x125d10168818ab]) (.rows [0x32cad50820ac,0x34aa150828ad,0x51bbf50828ad,0x5bcb0150830ae,0x995d4f50838af,0x62dbcb50838af])))
private def rs : Table ℕ := (.cat 350 (.cat 200 (.cat 100 (.cat 50 rs0 rs1) (.cat 50 rs2 rs3)) (.cat 100 (.cat 50 rs4 rs5) rs6)) (.cat 150 (.cat 100 (.cat 50 rs7 rs8) rs9) (.cat 100 (.cat 50 rs10 rs11) rs12)))
private abbrev rt := rowTest fac fs 1 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wrs0 : rs0.All (fun x => rt x=true) := by
  repeat' first | apply And.intro | exact checked_rows (P := rt) (xs := _) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wrs1 : rs1.All (fun x => rt x=true) := by
  repeat' first | apply And.intro | exact checked_rows (P := rt) (xs := _) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wrs2 : rs2.All (fun x => rt x=true) := by
  repeat' first | apply And.intro | exact checked_rows (P := rt) (xs := _) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wrs3 : rs3.All (fun x => rt x=true) := by
  repeat' first | apply And.intro | exact checked_rows (P := rt) (xs := _) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wrs4 : rs4.All (fun x => rt x=true) := by
  repeat' first | apply And.intro | exact checked_rows (P := rt) (xs := _) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wrs5 : rs5.All (fun x => rt x=true) := by
  repeat' first | apply And.intro | exact checked_rows (P := rt) (xs := _) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wrs6 : rs6.All (fun x => rt x=true) := by
  repeat' first | apply And.intro | exact checked_rows (P := rt) (xs := _) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wrs7 : rs7.All (fun x => rt x=true) := by
  repeat' first | apply And.intro | exact checked_rows (P := rt) (xs := _) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wrs8 : rs8.All (fun x => rt x=true) := by
  repeat' first | apply And.intro | exact checked_rows (P := rt) (xs := _) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wrs9 : rs9.All (fun x => rt x=true) := by
  repeat' first | apply And.intro | exact checked_rows (P := rt) (xs := _) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wrs10 : rs10.All (fun x => rt x=true) := by
  repeat' first | apply And.intro | exact checked_rows (P := rt) (xs := _) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wrs11 : rs11.All (fun x => rt x=true) := by
  repeat' first | apply And.intro | exact checked_rows (P := rt) (xs := _) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wrs12 : rs12.All (fun x => rt x=true) := by
  repeat' first | apply And.intro | exact checked_rows (P := rt) (xs := _) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem good : rs.All (fun x => rt x=true) := ⟨⟨⟨⟨wrs0,wrs1⟩,⟨wrs2,wrs3⟩⟩,⟨⟨wrs4,wrs5⟩,wrs6⟩⟩,⟨⟨⟨wrs7,wrs8⟩,wrs9⟩,⟨⟨wrs10,wrs11⟩,wrs12⟩⟩⟩
private def raw := firstMasks dm fac rs 21 624 134217728
private def ini (i : ℕ) : Option Mask :=
  if i = 646 then some ⟨2,0⟩ else
  if i = 647 then some ⟨4,0⟩ else
  if i = 648 then some ⟨32,0⟩ else
  if i = 649 then some ⟨268435456,0⟩ else
  if i = 650 then some ⟨4294967296,0⟩ else
  raw i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem inputs (t : ℕ) (ht : 71≤1+2*t) (hm : t%72=21) (no : ¬ Has (1+2*t))
    (i : ℕ) (a : Mask) (hi : ini i=some a) :
    a.TrueAt (fun j => assignment t (original j)) := by
  have h := firstMasks_true dm fac rs fs 21 624 134217728 1 2 t ht no domains good (by decide +kernel)
  unfold ini at hi
  split at hi
  · cases hi
    refine ⟨1, Or.inl ⟨?_, by decide⟩⟩
    unfold assignment
    rw [decide_eq_true_eq]
    change t / 1 % 2 = 1
    omega
  split at hi
  · cases hi
    refine ⟨2, Or.inl ⟨?_, by decide⟩⟩
    unfold assignment
    rw [decide_eq_true_eq]
    change t / 2 % 2 = 0
    omega
  split at hi
  · cases hi
    refine ⟨5, Or.inl ⟨?_, by decide⟩⟩
    unfold assignment
    rw [decide_eq_true_eq]
    change t / 4 % 2 = 1
    omega
  split at hi
  · cases hi
    refine ⟨28, Or.inl ⟨?_, by decide⟩⟩
    unfold assignment
    rw [decide_eq_true_eq]
    change t / 1 % 3 = 0
    omega
  split at hi
  · cases hi
    refine ⟨32, Or.inl ⟨?_, by decide⟩⟩
    unfold assignment
    rw [decide_eq_true_eq]
    change t / 3 % 3 = 1
    omega
  exact h i a hi
private def proofData0 : Table ℕ := (.cat 28 (.cat 14 (.cat 7 (.rows [0xa1c50c10b000000000000000000008020800000000000000000000000000000000000000000000000000000000000000000,0xa1c50c109000000000000000000000820800000000000000000000000000000000000000000000000000000000000000000,0x6c1460a2c0d0012000000000000000000000020800000000000000000000000000000000000000005400000000000000000000000,0xa2851216d000000000000000000001020800000000000000000000000000000000000000000000000000000000000000000,0x51c28d000000000000000000000020800000000000000000000000000000000000000004400000000000000000000000,0x50c094000000000000000000000600800000000000000000000000000000000000000000000000000000000000000000,0xa1c50c10a000000000000000000000420800000000000000000000000000000000000000000000000000000000000000000]) (.rows [0x50c098000000000000000000000440800000000000000000000000000000000000000000000000000000000000000000,0x50c097000000000000000000000410800000000000000000000000000000000000000000000000000000000000000000,0x50c09b000000000000000000000500800000000000000000000000000000000000000000000000000000000000000000,0xa500e00711498a48522011000000000000000000000400800000000000000000000000000000000000000000200000000000000000000000,0x52a290000000000000000000000400800000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c15e000000000000000000004040800000000000000000000000000000000000000000000000000000000000000000,0xa2851216c000000000000000000004020800000000000000000000000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x50c09d000000000000000000004008800000000000000000000000000000000000000000000000000000000000000000,0x53229814b81ac0de011000000000000000000004000800000000000000000000000000000000000000000210000000000000000000000,0x28a1448a1c50c15d000000000000000000000000000010400000400000000000000000000000000000000000000000000000000000,0x28a1448a1c50c066000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000,0xa28512058000000000000000000000000000010100000000000000000000000000000000000000000000000000000000000,0x28a1448a1c50c027000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000,0xa2450c04e000000000000000000000000000010080000000000000000000000000000000000000000000000000000000000]) (.rows [0x1440a1c50c0bd000000000000000000000000000090200000000000000000000000000000000000000000000000000000000000,0x1440a1c50c0bc000000000000000000000000000110200000000000000000000000000000000000000000000000000000000000,0x50c060000000000000000000000000000050200000000000000000000000000000000000000000000000000000000000,0x50c05e000000000000000000000000000210200000000000000000000000000000000000000000000000000000000000,0x902a31510a8454000e000000000000000000000000000010200000000000000000000000000000000000000000000000000000000000,0x24a01200000000000000000000000880000008000000000000000000000000000000001dc00000000000000000000000,0xa1c50c0ff000000000000000000008008800000000000000000000000000000000000000000000000000000000000000000]))) (.cat 14 (.cat 7 (.rows [0x50c096000000000000000000010008800000000000000000000000000000000000000000000000000000000000000000,0xa9c54c2a5000000000000000000000008800000080000000000000000000000000000000005c00000000000000000000000,0xa2450c13c000000000000000000000808800000000000000000000000000000000000000000000000000000000000000000,0x2891440a1c50c1c1000000000000000000001008800000000000000000000000000000000000000000000000000000000000000000,0x5142891440a1c50c277000000000000000000000008400000000009000006a40000000000000000000000000000000000000000000000,0x1440a1c50c231000000000000000000000008100104080000000000000000000000000000000000000000000000000000000000,0x1440a1c50c0b8000000000000000000000008200000000000000000040000000000000000000000000000000000000000000000]) (.rows [0x2ad1560aac0202aa0380aa45322a8000000000000000000000008000104080009000006a40000000000000000000000007000000000000000000000,0x5142891440a1c50c252000000000000000000000000000004080003000000a40000000000000000000000000000000000000000000000,0x1440a1c50c171000000000000000000000202000000000000000000640000000000000000000000000000000000000000000000,0xa2851217d000000000000000000000202000000000009000000000000000000000000000000000000000000000000000000,0x1440a1c50c119000000000000000000000201000000000000000000240000000000000000000000000000000000000000000000,0x8c564010000000000000000000000200000000000000000000240000000000000000000000002f00000000000000000000,0x5142891440a1c50c1b5000000000000000000000042000000000000000000040000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x1440a1c50c0b5000000000000000000000040100000000000000000040000000000000000000000000000000000000000000000,0x56a010000000000000000000000040000000000000000000040000000000000000000000007e00000000000000000000,0x1450a2450c0bb000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000,0xa2851207b000000000000000000000101000000000000000000000000000000000000000000000000000000000000000000,0xae056e0110000000000000000000000010000000000000000000000000000000000000000002b8000000000000000000000,0x1440a1c50c0b9000000000000000000000080400000000000000000040000000000000000000000000000000000000000000000,0xa1c50c055000000000000000000000040400000000000000000000000000000000000000000000000000000000000000000]) (.rows [0xaec574011000000000000000000000000400000000000000000040000000000000000000000338000000000000000000000,0xa1c50c10e000000000000000000008080800000000000000000000000000000000000000000000000000000000000000000,0xa1c50c10c000000000000000000001080800000000000000000000000000000000000000000000000000000000000000000,0x50c09a000000000000000000000880800000000000000000000000000000000000000000000000000000000000000000,0xa1c50c103000000000000000000010080800000000000000000000000000000000000000000000000000000000000000000,0xb0057e2be15e81a80de012000000000000000000000080800000000000000000000000000000000000000000400000000000000000000000,0x582071000000000000000000000080800000000000000000000000000000000000000000000000000000000000000000]))))
private def proofData1 : Table ℕ := (.cat 28 (.cat 14 (.cat 7 (.rows [0xa2851207a000000000000000000000081000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c052000000000000000000000080100000000000000000000000000000000000000000000000000000000000000000,0x1f1620ae8586010000000000000000000000080000000000000000000040000000000000000000000004a00000000000000000000,0x58a2c2000000000000000000000080000000000000000000040000000000000000000000004200000000000000000000,0xa1c50c056000000000000000000000080200000000000000000000000000000000000000000000000000000000000000000,0x58e2c6000000000000000000000080000000000000000000040000000000000000000000004000000000000000000000,0x2c80088af05722b600000000000000000000000000000000000000000004000000000000000000000033ea00000000000000000000]) (.rows [0x1440a1c50c0ba000000000000000000000024000000000000000000040000000000000000000000000000000000000000000000,0xa1c50c051000000000000000000000014000000000000000000000000000000000000000000000000000000000000000000,0x700400210118b2c594011000000000000000000000004000000000000000000040000000000000000000000080000000000000000000000,0x5142891440a1c50c1b6000000000000000000000084000000000000000000040000000000000000000000000000000000000000000000,0x59a2c6000000000000000000000080000000000000000000040000000000000000000000000200000000000000000000,0x2ce16600445922b4000000000000000000000000000000000000000000040000000000000000000000338a00000000000000000000,0x1450a2450c1af000000000000000000002040800000000000000000000000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x50c09f000000000000000000008040800000000000000000000000000000000000000000000000000000000000000000,0x50c099000000000000000000010040800000000000000000000000000000000000000000000000000000000000000000,0x691690b445a0012000000000000000000000040800000000000000000000000000000000000000005400000000000000000000000,0x1450a2450c206000000000000000000001008800000000001000000000000000000000000000000000000000000000000000000,0xa1c50c102000000000000000000001040800000000000000000000000000000000000000000000000000000000000000000,0x50c0a1000000000000000000001100800000000000000000000000000000000000000000000000000000000000000000,0x5ac2d515f0b5051c011000000000000000000001000800000000001000000000000000000000000000000210000000000000000000000]) (.rows [0xa1c50c100000000000000000000002200800000000000000000000000000000000000000000000000000000000000000000,0x50c09e000000000000000000008200800000000000000000000000000000000000000000000000000000000000000000,0x50c09c000000000000000000001200800000000000000000000000000000000000000000000000000000000000000000,0x50c095000000000000000000004200800000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c1d6000000000000000000000a00800000000000000000240000000000000000000000000000000000000000000000,0x16e01b45202db16d0b645b0012000000000000000000000200800000000000000000240000000000000000000000000000000000000000000000,0x5ba2d714d0a540222d30000000000000000000000008000000000010000002400000000000000000000001b8000000000000000000000]))) (.cat 14 (.cat 7 (.rows [0xa1c50c196000000000000000000000200200004080000000000000000000000000000000000000000000000000000000000,0x16383845be011000000000000000000000000200004080000000000000000000000000000000000138000000000000000000000,0x56a0110000000000000000000000001000000000000000000400000000000000000000003b8000000000000000000000,0x28a1448a1c50c127000000000000000000000200100000000000000000000000000000000000000000000000000000000000000000,0xb105c42e1000000000000000000000000100000000000000000040000000000000000000000138000000000000000000000,0xa1c50c050000000000000000000000200400000000000000000000000000000000000000000000000000000000000000000,0x5c82bc000000000000000000000000400000000000000000040000000000000000000000138000000000000000000000]) (.rows [0x28a1448a1c50c1bf000000000000000000000000000004080002400000000000000000000000000000000000000000000000000000,0x28a1448a1c50c067000000000000000000000000000000000008400000000000000000000000000000000000000000000000000000,0xa2851213a000000000000000000000000000004080004400000000000000000000000000000000000000000000000000000,0x1740b9c5cc009000000000000000000000000000004080000400000000000000000000000000000000000000000000000000000,0x1440a1c50c11e000000000000000000000000000004080000000000540000000000000000000000000000000000000000000000,0x5142891440a1c50c15f000000000000000000000000000000080000000000940000000000000000000000000000000000000000000000,0xbac5d4003000000000000000000000000000004080000000000140000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x5d800214f0ba401029c1728b8c5c02ce16f0b3c5662b115800240062af000000000000000000000000000004080000000000040000000000000000000000138000000000000000000000,0x5142891440a1c50c222000000000000000000000010200000000000000000a40000000000000000000000000000000000000000000000,0xa1c50c10d000000000000000000002010800000000000000000000000000000000000000000000000000000000000000000,0xa1c50c106000000000000000000001010800000000000000000000000000000000000000000000000000000000000000000,0xa1c50c105000000000000000000008010800000000000000000000000000000000000000000000000000000000000000000,0x50c0a0000000000000000000000810800000000000000000000000000000000000000000000000000000000000000000,0xa1c50c101000000000000000000010010800000000000000000000000000000000000000000000000000000000000000000]) (.rows [0x5120bf000000000000000000004010800000000000000000000000000000000000000000000000000000000000000000,0x17a0bcc5262f21788bc05de012000000000000000000000010800000000000000000000000000000000000000000000000000000000000000000,0xa28512079000000000000000000000010400000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c0b6000000000000000000000012000000000000000000040000000000000000000000000000000000000000000000,0xa1c50c054000000000000000000000010100000000000000000000000000000000000000000000000000000000000000000,0x5142891440a1c50c23b000000000000000000000000000104080000000000640000000000000000000000000000000000000000000000,0x5142891440a1c50c240000000000000000000000000000044080000000000640000000000000000000000000000000000000000000000]))))
private def proofData2 : Table ℕ := (.cat 28 (.cat 14 (.cat 7 (.rows [0x5142891440a1c50c23c000000000000000000000000000044080000000000a40000000000000000000000000000000000000000000000,0xbec5f4003000000000000000000000000000044080000000000240000000000000000000000000000000000000000000000,0xa1c50c08d000000000000000000000000000024080000000000000000000000000000000000000000000000000000000000,0x1450a2450c13d000000000000000000000000000084080000000000000000000000000000000000000000000000000000000000,0xa1c50c08c000000000000000000000000000204080000000000000000000000000000000000000000000000000000000000,0x2ec0010bfc5fc2fd17e00385f20031658be05ee2f617a83805dc010000000000000000000000010000004080000000000040000000000000000000000000000000000000000000000,0xa4453028f000000000000000000000020800000000000000000000000000000000000000000000000000000000000000000]) (.rows [0x1440a1c50c0b7000000000000000000000021000000000000000000040000000000000000000000000000000000000000000000,0xa1c50c057000000000000000000000020400000000000000000000000000000000000000000000000000000000000000000,0x1818c08594010000000000000000000000020000000000000000000040000000000000000000000002b00000000000000000000,0x608301000000000000000000000020000000000000000000040000000000000000000000002300000000000000000000,0x5142891440a1c50c238000000000000000000000022000000000009000000040000000000000000000000000000000000000000000000,0x1440a1c50c24e000000000000000000000020100104080000000000040000000000000000000000000000000000000000000000,0x1440a1c50c074000000000000000000000020200000000000000000000000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0xa785d200814e0bb00042ff17f0bf45f800e17c800c55e0091840c1c60c305000000000000000000000020000004080000000000040000000000000000000000000000000000000000000000,0x5142891440a1c50c23600000000000000000000000000000408000000000aa40000000000000000000000000000000000000000000000,0x1440a1c50c04d000000000000000000000000000000000000000001a40000000000000000000000000000000000000000000000,0xa1c50c104000000000000000000002100800000000000000000000000000000000000000000000000000000000000000000,0x1450a2450c1b0000000000000000000000900800000000000000000000000000000000000000000000000000000000000000000,0x61a30c0370b580d6012000000000000000000000100800000000000000000000000000000000000000008400000000000000000000000,0x2891440a1c50c1f5000000000000000000008100800000000000000000040000000000000000000000000000000000000000000000]) (.rows [0xa5061e30e000000000000000000000100800000000000000000040000000000000000000000000000000000000000000000,0x1440a1c50c11b000000000000000000000101000000000000000000240000000000000000000000000000000000000000000000,0xa1c50c053000000000000000000000102000000000000000000000000000000000000000000000000000000000000000000,0xc48622010000000000000000000000100000000000000000000240000000000000000000000004f00000000000000000000,0x5142891440a1c50c1b8000000000000000000000100400000000000000000040000000000000000000000000000000000000000000000,0xa2450c065000000000000000000000100200000000000000000000000000000000000000000000000000000000000000000,0x3a02118a8c50626310000000000000000000000100000000000000000000240000000000000000000000000000000000000000000000]))) (.cat 14 (.cat 7 (.rows [0xa28512178000000000000000000000008100000000009000000000000000000000000000000000000000000000000000000,0xa28512136000000000000000000000000000001080003000000000000000000000000000000000000000000000000000000,0x5142891440a1c50c281000000000000000000000008100000000122400005640000000000000000000000000000000000000000000000,0x1440a1c50c064000000000000000000000000000000000000000009640000000000000000000000000000000000000000000000,0x5142891440a1c50c24900000000000000000000000000000000000240006a640000000000000000000000000000000000000000000000,0x1440a1c50c0be0000000000000000000000000000000000000000aa640000000000000000000000000000000000000000000000,0x5142891440a1c50c19000000000000000000000000000000000000000001a640000000000000000000000000000000000000000000000]) (.rows [0x1440a1c50c1b2000000000000000000000000000001080000000006640000000000000000000000000000000000000000000000,0x5142891440a1c50c23f000000000000000000000000000081080000000000540000000000000000000000000000000000000000000000,0x70bac63e003000000000000000000000000000001080000000000140000000000000000000000000000360000000000000000,0x1440a1c50c230000000000000000000000008100201080000000000000000000000000000000000000000000000000000000000,0xaa80e02a90e20a6454e2a5000000000000000000000008800001080000000000000000000000000000000000000000000000000000000000,0xa285121dd000000000000000000000008400001080000000000000000000000000000000000000000000000000000000000,0x1440a1c50c24d000000000000000000000201000201080000000000040000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0xa2851216b000000000000000000000a00800000000000000000000000000000000000000000000000000000000000000000,0x16d81b45b22da16c0c94520012000000000000000000000200800000000000000000000000000000000000000000000000000000000000000000,0x64c01114d0a540d22d2168870c5aa0120000000000000000000000008000010800000000000000000000000000000000001b8000000000000000000000,0x5142891440a1c50c27d000000000000000000000200200201080001000000040000000000000000000000000000000000000000000000,0xa1c50c21b000000000000000000000200200081080000000000000000000000000000000000000000000000000000000000,0xa285121e0000000000000000000000040200001080000000000000000000000000000000000000000000000000000000000,0xa1c50c08e000000000000000000000000000021080000000000000000000000000000000000000000000000000000000000]) (.rows [0xa1c50c08b000000000000000000000000000041080000000000000000000000000000000000000000000000000000000000,0x5142891440a1c50c1c5000000000000000000000000000101080000000000000000000000000000000000000000000000000000000000,0x5142891440a1c50c143000000000000000000000000000000000002400000140000000000000000000000000000000000000000000000,0xb9c65c009000000000000000000000000000000000000400000140000000000000000000000000000000000004000000000,0xa2851217b000000000000000000000201000000000004400000000000000000000000000000000000000000000000000000,0xa2450c1b9000000000000000000000202000001080000000000000000000000000000000000000000000000000000000000,0x5142891440a1c50c279000000000000000000000200200001080004400000040000000000000000000000000000000000000000000000]))))
private def proofData3 : Table ℕ := (.cat 28 (.cat 14 (.cat 7 (.rows [0xa2851217c000000000000000000000200200000000002400000000000000000000000000000000000000000000000000000,0xb9c58e32a0088ccc664009000000000000000000000000200001080000400000040000000000000000000000138000000000000000000000,0x2e519a0b385983271678b886620101598cc000432f000000000000000000000000000001080000400000040000000000000000000000138000000000000000000000,0x14f0cd401032d1960cac58e32a0088ca465000e000000000000000000000000200001080000000000040000000000000000000000138000000000000000000000,0x65a32c1958a785ca3350040a7063000919b0b385983271678b885620101598c90004320000000000000000000000000000001080000000000040000000000000000000000138000000000000000000000,0x5142891440a1c50c20b00000000000000000000000000000000000900000a640000000000000000000000000000000000000000000000,0x5142891440a1c50c280000000000000000000000010200001080004400000640000000000000000000000000000000000000000000000]) (.rows [0x1440a1c50c26c000000000000000000000010200001080000000005640000000000000000000000000000000000000000000000,0xc68674005000000000000000000000010200001080000000001640000000000000000000000000000000000000000000000,0x5142891440a1c50c1ef000000000000000000000010200000000000000000140000000000000000000000000000000000000000000000,0xa1c50c193000000000000000000000011000001080000000000000000000000000000000000000000000000000000000000,0xb2c5ea2f717c0bd867a01019e00085dc00319d801063c00518e80186380071738ce4636009000000000000000000000010000001080000400000040000000000000000000000000000000000000000000000,0x53c2cb17c0bdc5ec2f519e8040678002177000c67600418f001467c00814e0c60670009000000000000000000000010000001080000000000040000000000000000000000000000000000000000000000,0xa1c50c192000000000000000000000100400001080000000000000000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0xe80846243151a00ae0020310000000000000000000000100000001080000000000040000000000000000000000000000000000000000000000,0x20301000000000000000000000020000000000000000000000000000000000000000000007700000000000000000000,0xa285121de000000000000000000000022000001080000000000000000000000000000000000000000000000000000000000,0xa1c50c191000000000000000000000020100001080000000000000000000000000000000000000000000000000000000000,0xc0c6103021650d10686342000000000000000000000020000001080000000000040000000000000000000000000000000000000000000000,0x1968cb06563451a08cfc66e01c00f008855a3231910040642320000000000000000000000000000001080000000000140000000000000000000000000000000000000000000000,0xa285122020000000000000000000000000000010800a4400000000000000000000000000000000000000000000000000000]) (.rows [0xa285120a5000000000000000000000000000000000124400000000000000000000000000000000000000000000000000000,0xa285120af000000000000000000000000000000000144400000000000000000000000000000000000000000000000000000,0xa285120a60000000000000000000000000000000000c4400000000000000000000000000000000000000000000000000000,0xd2869200b000000000000000000000000000000000044400000000000000000000000000000000000000000200000000000,0x5142891440a1c50c272000000000000000000000008100000000244400000040000000000000000000000000000000000000000000000,0x5142891440a1c50c283000000000000000000000008100081080224400000240000000000000000000000000000000000000000000000,0xa285121fe000000000000000000000000000001080214400000000000000000000000000000000000000000000000000000]))) (.cat 14 (.cat 7 (.rows [0x1450a2450c110000000000000000000000000000000000114400000000000000000000000000000000000000000000000000000,0xa285120ad000000000000000000000000000000000094400000000000000000000000000000000000000000000000000000,0x1a80d3c69c00b000000000000000000000000000001080014400000000000000000000000000000000000000000000000000000,0x6a23460010cb465832b1a28d0467e33700e00780442ad1918c880203210070d3469800a000000000000000000000000000001080204400000040000000000000000000000000000000000000000000000,0xd446a434b0050d2068e00b000000000000000000000000000001080004400000040000000000000000000000000000000000000000000000,0x1738d4c0123460010c7800a31d0030c70636007000000000000000000000000000001080000400002440000000000000000000000000000000000000000000000,0x5142891440a1c50c27c000000000000000000000008100000000122400000a40000000000000000000000000000000000000000000000]) (.rows [0x1450a2450c1120000000000000000000000000000000000a2400000000000000000000000000000000000000000000000000000,0x5142891440a1c50c26a0000000000000000000000000000010800c2400000040000000000000000000000000000000000000000000000,0xa285120a8000000000000000000000000000000000142400000000000000000000000000000000000000000000000000000,0x5142891440a1c50c1c6000000000000000000000000000000000000000095640000000000000000000000000000000000000000000000,0x5142891440a1c50c18f000000000000000000000000000000000000000025640000000000000000000000000000000000000000000000,0xd6800c35900380485142891440a1c50c27e00000000000000000000000810000000000000000564000000000000000000001ec00000000000000000000000,0x5142891440a1c50c26f000000000000000000008008100000000000000001640000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x5142891440a1c50c28200000000000000000000000810000000022240000aa40000000000000000000000000000000000000000000000,0x1440a1c50c1ed000000000000000000000008100000000000000006a40000000000000000000000000000000000000000000000,0x30b0020d786ba005000000000000000000000008100000000222400000a40000000000000000000000000000000000000000000000,0x5142891440a1c50c285000000000000000000010008100001080222400000240000000000000000000000000000000000000000000000,0x5142891440a1c50c284000000000000000000002008100001080222400000240000000000000000000000000000000000000000000000,0xa285120ae000000000000000000000000000000000242400000000000000000000000000000000000000000000000000000,0xa1c50c108000000000000000000004008100000000000000000000000000000000000000000000000000000000000000000]) (.rows [0xa1c50c107000000000000000000000408100000000000000000000000000000000000000000000000000000000000000000,0x5142891440a1c50c232000000000000000000000808100000000000000000040000000000000000000000000000000000000000000000,0xa285121ff000000000000000000000000000001080112400000000000000000000000000000000000000000000000000000,0x1450a2450c113000000000000000000000000000000000092400000000000000000000000000000000000000000000000000000,0xa285120ac000000000000000000000000000000000212400000000000000000000000000000000000000000000000000000,0x1b40d9c6cc00b000000000000000000000000000001080012400000000000000000000000000000000000000000000000000000,0x1738d4c0123691a3000868a34119f8cdc03801e0110ab46463220080d946c83631b100286c23601af800c6a800418d0d7000a35b000000000000000000000000000001080200400000040000000000000000000000000000000000000000000000]))))
private def proofData4 : Table ℕ := (.cat 28 (.cat 14 (.cat 7 (.rows [0xda85ce3530048d606ae00b000000000000000000000000000001080040400000040000000000000000000000000000000000000000000000,0x3460010d1468233f19b807003c0221568c8c6440101738d4c0123691b50dac0143560058d540063540020c68632005000000000000000000000000000001080000400000040000000000000000000000000000000000000000000000,0x53c3411a28cfc66e01c00f008855a32319100406d800814e0c6062e009000000000000000000000000000001080000000000040000000000000000000000000000000000000000000000,0xa2450c04f000000000000000000000000000008080000000000000000000000000000000000000000000000000000000000,0xa285120aa000000000000000000000000000000000143000000000000000000000000000000000000000000000000000000,0x6de00b000000000000000000000000000000000043000000000000000000000000000000000000000000280000000000,0x5142891440a1c50c255000000000000000000000000000001100243000000000000000000000000000000000000000000000000000000]) (.rows [0x1450a2450c1150000000000000000000000000000000000c3000000000000000000000000000000000000000000000000000000,0xa285120a7000000000000000000000000000000000113000000000000000000000000000000000000000000000000000000,0x6e600b000000000000000000000000000000000013000000000000000000000000000000000000000000280000000000,0x28a1448a1c50c241000000000000000000000000000001100213000000000000000000000000000000000000000000000000000000,0xa28512177000000000000000000000000000000100093000000000000000000000000000000000000000000000000000000,0xdd86ea374000000000000000000000000000001100013000000000000000000000000000000000000000000000000000000,0xa285120ab000000000000000000000000000000000123000000000000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x28a1448a1c50c160000000000000000000000000000000000223000000000000000000000000000000000000000000000000000000,0x1450a2450c1110000000000000000000000000000000000a3000000000000000000000000000000000000000000000000000000,0x1bd0de46f000b000000000000000000000000000000000023000000000000000000000000000000000000000000000000000000,0xa28512135000000000000000000000000000001100009000000000000000000000000000000000000000000000000000000,0x29c1be00246f63770050dc86e2370000000000000000000000000000001100001000000000000000000000000000000000000000000000000000000,0x5142891440a1c50c251000000000000000000000000000001100002400000a40000000000000000000000000000000000000000000000,0x1440a1c50c16f000000000000000000000100400000000000000000640000000000000000000000000000000000000000000000]) (.rows [0x1440a1c50c172000000000000000000000042000000000000000000640000000000000000000000000000000000000000000000,0xc487000110000000000000000000000020000000000000000006400000000000000000000002b8000000000000000000000,0x380200108b2859a011000000000000000000000004000000000000000000040000000000000000000000210000000000000000000000,0xe0858a2b91c080445762b6000000000000000000000000000000000000000000640000000000000000000000338a00000000000000000000,0x5142891440a1c50c273000000000000000000000008400000000093000000040000000000000000000000000000000000000000000000,0x28a1448a1c50c1f3000000000000000000000008100000000003000000000000000000000000000000000000000000000000000000,0x1bd8dc801401e0110e14708010000000000000000000000008000000000083000000040000000000000000000000004a00000000000000000000]))) (.cat 14 (.cat 7 (.rows [0x5142891440a1c50c271000000000000000000000020100000000093000000040000000000000000000000000000000000000000000000,0x1450a2450c215000000000000000000000040200010400000000000000000000000000000000000000000000000000000000000,0xa285121e2000000000000000000000200200010400000000000000000000000000000000000000000000000000000000000,0x1638c2055a3151c48e201ac011000000000000000000000000200010400000000000040000000000000000000000000000000000000000000000,0xa28512134000000000000000000000000000010400009000000000000000000000000000000000000000000000000000000,0xa7853600814e0e2c01237b1b90028714303181036070e010000000000000000000000020000010400080000000040000000000000000000000004800000000000000000000,0x462e402d0ac85c4010000000000000000000000200000000400000000000240000000000000000000000000a00000000000000000000]) (.rows [0x1440a1c50c220000000000000000000002040800000400000000000040000000000000000000000000000000000000000000000,0xd006a186048c71c011000000000000000000002000800000400000000000040000000000000000000000210000000000000000000000,0x50c173000000000000000000008100800000400000000000000000000000000000000000000000000000000000000000,0x7202d11530a2c57a011000000000000000000008000800000400000000000000000000000000000000000210000000000000000000000,0x50c174000000000000000000000808800000400000000000000000000000000000000000000000000000000000000000,0xd22bf1790a30724011000000000000000000000800800000400000000000000000000000000000000000300000000000000000000000,0x1440a1c50c221000000000000000000000900800000400000000000040000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x728393000000000000000000000800800000400000000000040000000000000000000000200000000000000000000000,0x5ba3951c88b5c71e29a14a80480dc06c1538b48580011000000000000000000000000800000400001000000240000000000000000000000010000000000000000000000,0xb2c5f02f717b03700202f5000000000000000000000010000010400000000000040000000000000000000000000200000000000000000000,0x1c50a785360081cb8e5871a3821628a707160091c60e185723811c180746fe010000000000000000000000000000010400080000000640000000000000000000000000000000000000000000000,0xa28512276000000000000000000000008400010400243000000000000000000000000000000000000000000000000000000,0xa7853600814e0e2c01201e0110e14732010000000000000000000000008000010400240000000000000000000000000000000004a00000000000000000000,0xa28512226000000000000000000000020100000000243000000000000000000000000000000000000000000000000000000]) (.rows [0x5142891440a1c50c268000000000000000000000000000010400213000000040000000000000000000000000000000000000000000000,0x53c29b0040a707160091bd8e700143031810360736010000000000000000000000020000010400200000000040000000000000000000000004a00000000000000000000,0x14f0a6c0103971cb0e3453838b0048dec73800a1ce8b147342b91c0804003a2e1000000000000000000000000000010400200000000640000000000000000000000004600000000000000000000,0x14f0a6c01029c1c580246f639c0050e5c72c38d1c10e7458a39a1cf0aec6fe011000000000000000000000000000010400200000000640000000000000000000000000200000000000000000000,0x28a1448a1c50c1c0000000000000000000000000000004400009000000000000000000000000000000000000000000000000000000,0xa28512139000000000000000000000000000004400003000000000000000000000000000000000000000000000000000000,0xa28512093000000000000000000000000000004400000400000000000000000000000000000000000000000000000000000]))))
private def proofData5 : Table ℕ := (.cat 28 (.cat 14 (.cat 7 (.rows [0xa787440081d08e80538009000000000000000000000000000004400000000000000000000000000000000000000000000000000000000000,0x512025000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000,0xc005802e00c000000000000000000000000000002000000000000000000000000000000000000000000000a00000000000000,0xa1c50c026000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000,0x6874c00d000000000000000000000000000000800000000000000000000000000000000000000000019000000000000000,0x1450a2450c114000000000000000000000000000000000229000000000000000000000000000000000000000000000000000000,0xa285120a40000000000000000000000000000000000a9000000000000000000000000000000000000000000000000000000]) (.rows [0x28a1448a1c50c243000000000000000000000000000008800129000000000000000000000000000000000000000000000000000000,0xa285120a9000000000000000000000000000000000149000000000000000000000000000000000000000000000000000000,0x28a1448a1c50c242000000000000000000000000000008800249000000000000000000000000000000000000000000000000000000,0xa285122010000000000000000000000000000088000c9000000000000000000000000000000000000000000000000000000,0x1d68eb075600b000000000000000000000000000008800049000000000000000000000000000000000000000000000000000000,0xa28512205000000000000000000000000000008800099000000000000000000000000000000000000000000000000000000,0xa28512200000000000000000000000000000008800119000000000000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0xa285121fc000000000000000000000000000008800219000000000000000000000000000000000000000000000000000000,0x1d88ec075e00b000000000000000000000000000008800019000000000000000000000000000000000000000000000000000000,0xec875c00a1d50ea475000b000000000000000000000000000008800009000000000000000000000000000000000000000000000000000000,0xa28512133000000000000000000000000000008800003000000000000000000000000000000000000000000000000000000,0x1450a2450c0fe000000000000000000000000000008800000400000000000000000000000000000000000000000000000000000,0x1440a1c50c077000000000000000000000000000008400000000000040000000000000000000000000000000000000000000000,0x1440a1c50c075000000000000000000000000000008100000000000040000000000000000000000000000000000000000000000]) (.rows [0xedc76c00c000000000000000000000000000008000000000000040000000000000000000000000000000a80000000000000,0x14f0ee076a00814e0ed00123b3000000000000000000000000000008000000000000040000000000000000000000000000000280000000000000,0xa285120cf000000000000000000000000000088200000000000000000000000000000000000000000000000000000000000,0x11401a3ba000000000000000000000000000080200000000000000000000000000000000000000000015000000000000000,0xa2450c0b0000000000000000000000000000084200000000000000000000000000000000000000000000000000000000000,0xa285120d0000000000000000000000000000024200000000000000000000000000000000000000000000000000000000000,0x1448a1c50c116000000000000000000000000000022200000000000000000000000000000000000000000000000000000000000]))) (.cat 14 (.cat 7 (.rows [0x208ef801a3bd000000000000000000000000000020200000000000000000000000000000000000000000011000000000000000,0x1448a1c50c117000000000000000000000000000108200000000000000000000000000000000000000000000000000000000000,0x1440a1c50c132000000000000000000000000000102200000000000040000000000000000000000000000000000000000000000,0xa1c50c08a000000000000000000000000000104200000000000000000000000000000000000000000000000000000000000,0x1e10f0478000d000000000000000000000000000100200000000000040000000000000000000000000000011000000000000000,0xa1c50c08f000000000000000000000000000204200000000000000000000000000000000000000000000000000000000000,0x430238f1008c00d000000000000000000000000000200200000000000000000000000000000000000000000010000000000000000]) (.rows [0x50c05c000000000000000000000000000041200000000000000000000000000000000000000000000000000000000000,0x50c05d000000000000000000000000000044200000000000000000000000000000000000000000000000000000000000,0x441e38f1809400d000000000000000000000000000040200000000000000000000000000000000000000000010000000000000000,0xf2078a3c31df80387783bb000000000000000000000000000000200000000000040000000000000000000000000000011000000000000000,0x1e48ee474e3a50068e9074600c000000000000000000000000000000000000000000040000000000000000000000000000011080000000000000,0x512073000000000000000000000000000101200000000000000000000000000000000000000000000000000000000000,0x50c05b000000000000000000000000000021200000000000000000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x1440a1c50c1be000000000000000000000000000081200000000000640000000000000000000000000000000000000000000000,0x1440a1c50c11f000000000000000000000000000001100000000000640000000000000000000000000000000000000000000000,0x1440a1c50c078000000000000000000000000000001400000000000040000000000000000000000000000000000000000000000,0x6479e3ce0060a907903c51e68f3001c3cb000000000000000000000000000001000000000000640000000000000000000000000000000080000000000000,0x1e80a7879429d00d8a9001829b0040a707160091bd8e2873e3980058dcc6de00a000000000000000000000000000000000000000000640000000000000000000000000000000080000000000000,0xa2851217a000000000000000000000008400000000004400000000000000000000000000000000000000000000000000000,0x1440a1c50c11a000000000000000000000008400000000000000000140000000000000000000000000000000000000000000000]) (.rows [0x15501c05522991538a98248012000000000000000000000008800000100000000000000000000000000000000000000000000000000000000000,0x28a1448a1c50c22e000000000000000000000008100001100000000000000000000000000000000000000000000000000000000000,0x5142891440a1c50c223000000000000000000000202000000000000000000940000000000000000000000000000000000000000000000,0x5a401200000000000000000000004080000000000000000000000000000000000000000fc00000000000000000000000,0xd23d700000000000000000000004080000000000000000000000000000000000000000f400000000000000000000000,0x1440a1c50c21f000000000000000000002040800000100000000000040000000000000000000000000000000000000000000000,0x56e2b406a00405242d514b84987b23d8000000000000000000000040000001100000000000040000000000000000000000004500000000000000000000]))))
private def proofData6 : Table ℕ := (.cat 28 (.cat 14 (.cat 7 (.rows [0xa285121da000000000000000000000200200001100000000000000000000000000000000000000000000000000000000000,0x16383507b6011000000000000000000000000200001100000000000000000000000000000000000138000000000000000000000,0x5842cc19300445783da000000000000000000000000800001100000000000040000000000000000000000138100000000000000000000,0x1440a1c50c248000000000000000000000008100001100000000000940000000000000000000000000000000000000000000000,0xbac53a3ca00e8b105f02e215a8f781c8011000000000000000000000000100000100000000000940000000000000000000000000000000000000000000000,0x5142891440a1c50c23d000000000000000000000000000081100000000000540000000000000000000000000000000000000000000000,0x1440a1c50c130000000000000000000000000000201100000000000040000000000000000000000000000000000000000000000]) (.rows [0xa1c50c142000000000000000000000000000821100000000000000000000000000000000000000000000000000000000000,0x1440a1c50c1cb000000000000000000000000000421100000000000040000000000000000000000000000000000000000000000,0x7c609004882487c400f000000000000000000000000000021100000000000040000000000000000000000000000000000000000000000,0x50c061000000000000000000000000000101100000000000000000000000000000000000000000000000000000000000,0x1440a1c50c263000000000000000000000202000081100000000000240000000000000000000000000000000000000000000000,0x3dc1670b747ba2e1000000000000000000000000800001100000000000240000000000000000000000138000000000000000000000,0x1728f707ca0421f20f8401c3e71678b887cc2b3000000000000000000000000000001100000000000240000000000000000000000138000000000000000000000])) (.cat 7 (.rows [0x7b82e51670fa000432f1660f940843e41f080387c00031ef8f747b83da0088f58660010000000000000000000000000000001100000400000040000000000000000000000138000000000000000000000,0x3a0211890c546282b80080a5038430e000000000000000000000100000001100000000000040000000000000000000000000000000000000000000000,0xc0c61030216503941c8342000000000000000000000020000001100000000000040000000000000000000000000000000000000000000000,0x5142891440a1c50c25f000000000000000000000010200001100000000000040000000000000000000000000000000000000000000000,0x1658be05ee2f617a835c7d8010000000000000000000000010000001100000000000040000000000000000000000000000000000000000000000,0xfb47d63ea1738fa403801e0110ab47aa3d40080f4c7a40020048f446fc003000000000000000000000000000001100000400000040000000000000000000000000000000080000000000000,0xa285120d1000000000000000000000000000081200000000000000000000000000000000000000000000000000000000000]) (.rows [0x7903c51e60f2c7de00e000000000000000000000000000001200000000000000000000000000000000000000000010000000000000000,0x29e1e5006479e3f00060fb801037d000000000000000000000000000000000000000000040000000000000000000000000000010080000000000000,0x14f0fc403036e1b680345fe2fd17f0ba401029c176000862c2fc0070be400630b157801001230a0028c246002ed00e00780442ae000000000000000000000000000000000000000000040000000000000000000000000000010000000000000000,0x15501c05522991538a98246012000000000000000000000008800000400000000000000000000000000000000000000000000000000000000000,0x1b861801200000000000000000000010080000000000000000000000000000000000000000dc00000000000000000000000,0x5142891440a1c50c266000000000000080200000000000000000000000005940000000000000000000000000000000000000000000000,0xa285120c1000000000000010200000000000000000000000000000000000000000000000000000000000000000000000000]))) (.cat 14 (.cat 7 (.rows [0xa1c50c082000000000000002200000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c081000000000000020200000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c080000000000000008200000000000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c24a000000000000410020000000000000000000000000940000000000000000000000000000000000000000000000,0x1440a1c50c26d000000000040010020000000000000000000000005940000000000000000000000000000000000000000000000,0x1440a1c50c1cf000000000001010020000000000000000000000000000000000000000000000000000000000000000000000000,0x50c151000000000020010020000000000000000000000000000000000000000000000000000000000000000000000000]) (.rows [0xa1c50c1aa000000000100010020000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c1a2000000000010010020000000000000000000000000000000000000000000000000000000000000000000000000,0x1450a2450c21a000000000008010020000000000000000000000000000000000000000000000000000000000000000000000000,0xa285121e7000000000002010020000000000000000000000000000000000000000000000000000000000000000000000000,0x512187000000000004010020000000000000000000000000000000000000000000000000000000000000000000000000,0x512186000000000080010020000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c1a4000000000000440020000000000000000000000000000000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x50c15a000000000002040020000000000000000000000000000000000000000000000000000000000000000000000000,0x50c156000000000010040020000000000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c22b000000000008040020000000000000000000000000140000000000000000000000000000000000000000000000,0xa1c50c1a5000000000001040004000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c1a3000000000001040020000000000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c12a000000000000040001000000000000000000000000040000000000000000000000000000000000000000000000,0x6640a0141024810013000000000001040000000000000000000000000000040000000000000000792000000000000000000000000000]) (.rows [0xa285121e4000000000040040020000000000000000000000000000000000000000000000000000000000000000000000000,0x512188000000000080040020000000000000000000000000000000000000000000000000000000000000000000000000,0x50c155000000000010020020000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c1a7000000000008020020000000000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c1d0000000000080020020000000000000000000000000000000000000000000000000000000000000000000000000,0x50c159000000000000820020000000000000000000000000000000000000000000000000000000000000000000000000,0x50c154000000000100020020000000000000000000000000000000000000000000000000000000000000000000000000]))))
private def proofData7 : Table ℕ := (.cat 28 (.cat 14 (.cat 7 (.rows [0x50c207000000000004020020000001000000000000000000000000000000000000000000000000000000000000000000,0x1450a2450c218000000000001020020000000000000000000000000000000000000000000000000000000000000000000000000,0xa285121e3000000000040020020000000000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c259000000000008080020000001000000000000000000040000000000000000000000000000000000000000000000,0x1440a1c50c20f000000000100080020000000000000000000000000040000000000000000000000000000000000000000000000,0xa1c50c1a6000000000080080020000000000000000000000000000000000000000000000000000000000000000000000000,0x50c1ee000000000010080020000000000000400000000000000000000000000000000000000000000000000000000000]) (.rows [0xa2450c1bc000000000040080020000000000000000000000000000000000000000000000000000000000000000000000000,0x51217e000000000000480020000000000000000000000000000000000000000000000000000000000000000000000000,0x50c15c000000000010100020000000000000000000000000000000000000000000000000000000000000000000000000,0x50c253000000000080100020000201000000000000000000000000000000000000000000000000000000000000000000,0x50c15b000000000000500020000000000000000000000000000000000000000000000000000000000000000000000000,0xa285121e8000000000001100020000000000000000000000000000000000000000000000000000000000000000000000000,0x512185000000000004100020000000000000000000000000000000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x512184000000000008100020000000000000000000000000000000000000000000000000000000000000000000000000,0x421210107c83c41d07910701e6015000000000000100020000201000000000000000000000000000000022800000000000000000000000000000000,0x1440a1c50c211000000000080008020000000000000000000000000040000000000000000000000000000000000000000000000,0x1440a1c50c22c000000000010008020000000000000000000000000140000000000000000000000000000000000000000000000,0x50c157000000000004008020000000000000000000000000000000000000000000000000000000000000000000000000,0xa285121e6000000000001008020000000000000000000000000000000000000000000000000000000000000000000000000,0x50c158000000000000408020000000000000000000000000000000000000000000000000000000000000000000000000]) (.rows [0x42721310941f40fc21203f4846015000000000000008020000000000000000000000000140000000000022800000000000000000000000000000000,0x1440a1c50c25b000000000000900020000000000000000000000001940000000000000000000000000000000000000000000000,0x1440a1c50c1d3000000000000880020000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c19b000000000000a00020000000000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c04c000000000000000000000000000000000000000002940000000000000000000000000000000000000000000000,0x21600101f00f421590a8852014000000000000800020000000000000000000000000940000000000000037800000000000000000000000000000,0x1440a1c50c1b3000000000000000000000000000010400000000009540000000000000000000000000000000000000000000000]))) (.cat 14 (.cat 7 (.rows [0x5142891440a1c50c237000000000000000000000000000010400000000005540000000000000000000000000000000000000000000000,0x1440a1c50c06300000000000000000000000000000000000000000a540000000000000000000000000000000000000000000000,0x5142891440a1c50c13f000000000000000000000000000000000000000006540000000000000000000000000000000000000000000000,0x10c4860005000000000000000000000000000000000000000002540000000000000000000000000000000000000000000000,0xfc854829f00d8a7401843200210bc85c005000000000000000000000000000000000000000000540000000000000000000000000000000000000000000000,0x1440a1c50c1d1000000000020100020000000000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c1cd000000000020080020000000000000000000000000000000000000000000000000000000000000000000000000]) (.rows [0x50c152000000000020020020000000000000000000000000000000000000000000000000000000000000000000000000,0x50c147000000000020000820000000000000000000000000000000000000000000000000000000000000000000000000,0x7c83b81ea43721b10d4868014000000000020000020000000000000000000000000000000000000000213000000000000000000000000000000,0x1440a1c50c229000000000002200020000000000000000000000000140000000000000000000000000000000000000000000000,0x1440a1c50c22a000000000002100020000000000000000000000000140000000000000000000000000000000000000000000000,0x50c14b000000000002080020000000000000000000000000000000000000000000000000000000000000000000000000,0x1f643b20290e8872014000000000002000020000000000000000000000000140000000000000037800000000000000000000000000000])) (.cat 7 (.rows [0x10f050c153000000000002000020000000000000000000000000140000000000000017800000000000000000000000000000,0x10f48704330018fc854829f00d8a7401842d214108802841b20d10641d6418075105c82c015000000000000000020000201000000000000000000140000000000000277800000000000000000000000000000,0x43821e90f882a4142099048822410078903c81c015000000000000000020000201000000000000000000140000000000000257800000000000000000000000000000,0x1440a1c50c20c000000000008000820000000000000000000000000040000000000000000000000000000000000000000000000,0x50c148000000000001000820000000000000000000000000000000000000000000000000000000000000000000000000,0x50c14a000000000004000820000000000000000000000000000000000000000000000000000000000000000000000000,0x50c149000000000080000820000000000000000000000000000000000000000000000000000000000000000000000000]) (.rows [0x50c146000000000010000820000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c19c000000000000800820000000000000000000000000000000000000000000000000000000000000000000000000,0xa285121e9000000000000400820000000000000000000000000000000000000000000000000000000000000000000000000,0xa2450c1bb000000000040000820000000000000000000000000000000000000000000000000000000000000000000000000,0xa2450c1ba000000000002000820000000000000000000000000000000000000000000000000000000000000000000000000,0x51217f000000000100000820000000000000000000000000000000000000000000000000000000000000000000000000,0x112489044722311148884432211104880015000000000000000820000000000000000000000000040000000000020000000000000000000000000000000000]))))
private def proofData8 : Table ℕ := (.cat 28 (.cat 14 (.cat 7 (.rows [0x1440a1c50c25a000000000100004020000001000000000000000000040000000000000000000000000000000000000000000000,0x1440a1c50c22d000000000010004020000000000000000000000000140000000000000000000000000000000000000000000000,0x1440a1c50c20e000000000002004020000000000000000000000000040000000000000000000000000000000000000000000000,0x50c14c000000000008004020000000000000000000000000000000000000000000000000000000000000000000000000,0x50c14d000000000000804020000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c19e000000000004004020000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c19f000000000040004020000000000000000000000000000000000000000000000000000000000000000000000000]) (.rows [0x3b48a2450077913c1d844e2269130896015000000000000004020000001000000000000000000140000000000020000000000000000000000000000000000,0x50c239000000000010001020000000000010400000000000000000000000000000000000000000000000000000000000,0x1450a2450c217000000000004001020000000000000000000000000000000000000000000000000000000000000000000000000,0x512183000000000040001020000000000000000000000000000000000000000000000000000000000000000000000000,0x50c145000000000000801020000000000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c1d2000000000008001020000000000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c212000000000020001020000000000000000000000000040000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x1440a1c50c214000000000080001020000000000000000000000000040000000000000000000000000000000000000000000000,0x1440a1c50c213000000000100001020000000000000000000000000040000000000000000000000000000000000000000000000,0x7e42a414f806c53a00c22d11648b045707483a08ac0e722a91508a6015000000000000001020000000000000000000000000040000000000000000000000000000000000000000000000,0x22d90e08a444a21f903481840b07b03dc80e0f42031014808015000000000000000020000201000000000000000000140000000000000212792000000000000000000000000000,0x1450a2450c219000000000080002020000000000000000000000000000000000000000000000000000000000000000000000000,0xa285121e5000000000002002020000000000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c1d4000000000008002020000000000000000000000000000000000000000000000000000000000000000000000000]) (.rows [0x1440a1c50c1ce000000000100002020000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c1a9000000000000802020000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c1a8000000000001002020000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c1a1000000000040002020000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c1a0000000000004002020000000000000000000000000000000000000000000000000000000000000000000000000,0x50c150000000000020002020000000000000000000000000000000000000000000000000000000000000000000000000,0x50c14f000000000010002020000000000000000000000000000000000000000000000000000000000000000000000000]))) (.cat 14 (.cat 7 (.rows [0x50c14e000000000000402020000000000000000000000000000000000000000000000000000000000000000000000000,0x23391988ca46423191888c246022f91788ba015000000000000002020000000000000000000000000000000000000000000000000000000000000000000000000,0x5142891440a1c50c140000000000000000000000000000000000000000009940000000000000000000000000000000000000000000000,0x50c121000000000000100004000001000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c216000000000000040004000201000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c262000000000000000804000000000010400000000000940000000000000000000000000000000000000000000000,0x1440a1c50c12b000000000000002004000000000000000000000000040000000000000000000000000000000000000000000000]) (.rows [0x50c122000000000000001004000001000000000000000000000000000000000000000000000000000000000000000000,0x1f900b005c03801c80f08dc46d23611ac8d4014000000000000000004000201000000400000000000940000000000000200000000000000000000000000000000,0x1f90a9053e01b14e803086600323790b0008469002804c8d045c20190088024001ff8ff87fa3fc1fd83c07f40150000000000000000000002010000000000000000001400000000000002007db000000000000000000000000000,0x5142891440a1c50c23a000000000000002010000000000000000000000000940000000000000000000000000000000000000000000000,0xa2851221d000000000000010010000000000010400000000000000000000000000000000000000000000000000000000000,0xa285121c8000000000000040010000000000000000003000000000000000000000000000000000000000000000000000000,0xa285120cd000000000000001010000000000000000000000000000000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0xa285120c8000000000000020010000000000000000000000000000000000000000000000000000000000000000000000000,0xa285120c6000000000000008010000000000000000000000000000000000000000000000000000000000000000000000000,0x219800c7e42a414f806c53a00c14f0a6c01038b00480c00641680d691d88ea47423991c88e2014000000000000000010000201000000000000000000140000000000000200000000000000000000004000000000,0xa28512234000000000000000880000201000000000000000000000000000000000000000000000000000000000000000000,0x5142891440a1c50c1f8000000000000001080000000000000000000000000040000000000000000000000000000000000000000000000,0xa285120cc000000000000040080000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c1ec000000000000004080000000000010400000000000000000000000000000000000000000000000000000000000]) (.rows [0x1440a1c50c12c000000000000002080000000000000000000000000040000000000000000000000000000000000000000000000,0xa1c50c084000000000000010080000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c07c000000000000080080000000000000000000000000000000000000000000000000000000000000000000000000,0x3f21520a7c03629d00600f48fc47d23e11ec8f447923c0588356014000000000000000080000201000000000000000000040000000000000200000000000000000000000000000000,0xa2851221c000000000000020008000000000010400000000000000000000000000000000000000000000000000000000000,0xa285120c2000000000000004008000000000000000000000000000000000000000000000000000000000000000000000000,0xa285120c0000000000000001008000000000000000000000000000000000000000000000000000000000000000000000000]))))
private def proofData9 : Table ℕ := (.cat 28 (.cat 14 (.cat 7 (.rows [0x512072000000000000000808000000000000000000000000000000000000000000000000000000000000000000000000,0x5142891440a1c50c1f9000000000000100008000000000000000000000000040000000000000000000000000000000000000000000000,0xa1c50c07d000000000000002008000000000000000000000000000000000000000000000000000000000000000000000000,0x3f21520a7c03629d00600a406603b242921090648224092002ca014000000000000000008000000000000000000000000040000000000000200000000000000000000000000000000,0x12188fe47723800bc7f23f81fb858c7ec1670b309607ea014000000000000000000000201000010400000000005940000000000000200543000000000000000004000000000,0x1440a1c50c24b000000000000020400000201000000000000000000040000000000000000000000000000000000000000000000,0x5142891440a1c50c1f7000000000000008400000000000000000000000000040000000000000000000000000000000000000000000000]) (.rows [0x28a1448a1c50c18d000000000000040400000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c1ea000000000000002400000000000010400000000000000000000000000000000000000000000000000000000000,0x1440a1c50c12e000000000000080400000000000000000000000000040000000000000000000000000000000000000000000000,0xa1c50c088000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000,0x3f21520a7c03629d00600d407c03f246923091648a24486b0910014000000000000000400000201000000000000000000040000000000000200000000000000000000000000000000,0x50c120000000000000004100000001000000000000000000000000000000000000000000000000000000000000000000,0x28a1448a1c50c18b000000000000000900000000000000000000000000000000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x28a1448a1c50c18a000000000000080100000000000000000000000000000000000000000000000000000000000000000000000000,0xa285120ce000000000000008100000000000000000000000000000000000000000000000000000000000000000000000000,0xa285120cb000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000,0xa285120c5000000000000020100000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c07f000000000000010100000000000000000000000000000000000000000000000000000000000000000000000000,0x1520a7c03629d00612542c81690b51250926492248924091e014000000000000000100000001000010000000000000000000000000000200000000000000000000000000000000,0x5142891440a1c50c267000000000000000801000000000000000000000005940000000000000000000000000000000000000000000000]) (.rows [0x1440a1c50c24c000000000000020001000201000000000000000000040000000000000000000000000000000000000000000000,0xa2851221e000000000000100001000000000010400000000000000000000000000000000000000000000000000000000000,0xa285121c9000000000000010001000000000000000003000000000000000000000000000000000000000000000000000000,0xa285121c7000000000000004001000000000000000003000000000000000000000000000000000000000000000000000000,0xa285120c3000000000000002001000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c087000000000000008001000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c086000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000]))) (.cat 14 (.cat 7 (.rows [0x219800c85800423480147e42a414f806c53a00c14f0a6c01038b00480d093c49d24e102893649a24c926092e014000000000000000001000201000000000000000000140000000000000200000000000000000000004000000000,0x28a1448a1c50c18e000000000000100040000000000000000000000000000000000000000000000000000000000000000000000000,0x28a1448a1c50c18c000000000000002040000000000000000000000000000000000000000000000000000000000000000000000000,0xa285120ca000000000000004040000000000000000000000000000000000000000000000000000000000000000000000000,0xa285120c9000000000000010040000000000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c12d000000000000001040000000000000000000000000040000000000000000000000000000000000000000000000,0xa005402b01680d89484a32511284940014000000000000000040000000000000000000000000040000000000000200000000000000000000000000000000]) (.rows [0xa1c50c083000000000000080002000000000000000000000000000000000000000000000000000000000000000000000000,0xa285120c4000000000000001002000000000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c12f000000000000000802000000000000000000000000040000000000000000000000000000000000000000000000,0xa2450c0a3000000000000002002000000000000000000000000000000000000000000000000000000000000000000000000,0xa2450c0a2000000000000010002000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c089000000000000020002000000000000000000000000000000000000000000000000000000000000000000000000,0xc49564aa25492a094e1ae01b80e894c014000000000000000002000201000000000000000000040000000000000200000000000000000000000000000000])) (.cat 7 (.rows [0xa28512235000000000000200001000201000000000000000000000000000000000000000000000000000000000000000000,0x2d0c9895a010000000000000200001000200000000400000000000000000000000000000000000004700000000000000000000,0x1440a1c50c20d000000000040200020000000000000000000000000040000000000000000000000000000000000000000000000,0x1440a1c50c1cc000000000080200020000000000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c210000000000010200020000000000000000000000000040000000000000000000000000000000000000000000000,0x50c144000000000100200020000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c19d000000000008200020000000000000000000000000000000000000000000000000000000000000000000000000]) (.rows [0x512182000000000020200020000000000000000000000000000000000000000000000000000000000000000000000000,0x512181000000000000600020000000000000000000000000000000000000000000000000000000000000000000000000,0x512180000000000001200020000000000000000000000000000000000000000000000000000000000000000000000000,0x25b12d496842b25992c89620e625812bc872015000000000000200020000000000000000000000000140000000000000000000000000000000000000000000000,0xa285121ca000000000000200100000000000000000003000000000000000000000000000000000000000000000000000000,0xa1c50c1eb000000000000200004000000000010400000000000000000000000000000000000000000000000000000000000,0x1450a2450c1b4000000000000200008000000000000000001000000000000000000000000000000000000000000000000000000]))))
private def proofData10 : Table ℕ := (.cat 28 (.cat 14 (.cat 7 (.rows [0x5142891440a1c50c1fa000000000000200200000000000000000000000000040000000000000000000000000000000000000000000000,0xa285120c7000000000000200010000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c085000000000000200002000000000000000000000000000000000000000000000000000000000000000000000000,0xa1c50c07e000000000000200040000000000000000000000000000000000000000000000000000000000000000000000000,0x7e42a414f806c53a00c14f0a6c01038b0048e2859c2cc02012f897a4bc25d92e89724b80b092dc95c013000000000000200000000200000000000000000000140000000000000000000000000500000000004000000000,0x3f21520a7c03629d0060e2859c39714f0a6c0102cf0088e3c72a2d714d0a547223d7000000000000000000000000000000000000000000040000000000000000000000328000000000000000000000,0x1f90a9053e01b14e80307142ce1cb8a7853600816f0b3c0b42b3000000000000000000000000000000000000000000240000000000000000000000128500000000000000000000]) (.rows [0x3f21520a7c03629d0060e281b0305000000000000000000000020000000000000000000040000000000000000000000000100000000000000000000,0x1b78dc873600b000000000000000000000020100000000043000000000000000000000000000000000000000000000000000000,0xfc854829f00d8a7401829e14d80207160091ce0dcc70e00b000000000000000000000020100000000010000000040000000000000000000000000000000000004000000000,0xa787e42a414f806c53a00c14d80207160091bd8e2872e01d17193100144c3000000000000000000000000100000000000000000040000000000000000000000008000000000004000000000,0x26293087e42a414f806c53a00c1c50b3859839717293040044c002d0c980204bf219800c85800423480149584a524f925891c487000000000000000000000000000000000000000000040000000000000000000000108000000000004000000000,0x7e42a414f806c53a00c1c50b3859839714f0a6c0104c52630c486282b80080c3c61a32616b8a6852a3f4000000000000000000000000000000000000000000040000000000000000000000008000000000004000000000,0xa787e42a414f806c53a00c14d802098e38b0048e2859c2cc1f98e18738374000000000000000000000000000000000010000000040000000000000000000000000000000000004000000000])) (.cat 7 (.rows [0xfc854801b14f8a7853a00c14d8e280102ce1c58b3001237b26380780443851f9804070c4c80050dbc73200b000000000000000000000000000000000000000000040000000000000000000000000000000000004000000000,0x13247e42a400d8a7c53c29d14e003001029b000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000,0x994001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080,0x132c5142891440a1c50c224000000000000000000000010200000000000000000600000000000000000000000000000000000000000000000,0x1440a1c50c04b000000000000000000000000000000000000000001a80000000000000000000000000000000000000000000000,0x1440a1c50c225000000000000000000000010200000100000000002a80000000000000000000000000000000000000000000000,0x265933899a004000000000000000000000010200000100000000000a00000000000000000000000000000000000000000000000]) (.rows [0xef478400e0000000000000000000000000000042000000000000000000000000000000000000000002c0000000000000000,0x1700b006008a00c000000000000000000000000000082000000000000000000000000000000000000000000000800000000000000,0x1d3934477800d000000000000000000000000000080200000000000000000000000000000000000000000019000000000000000,0x1450a2450c13e000000000000000000000000000102200000000000000000000000000000000000000000000000000000000000,0xef808200d000000000000000000000000000020200000000000000000000000000000000000000000015000000000000000,0x3c81e2935001c3bb000000000000000000000000000000200000000000000000000000000000000000000000115000000000000000,0x26a8f009a600d000000000000000000000000000000200000000000000000000000000000000000000000015000000000000000]))) (.cat 14 (.cat 7 (.rows [0x9860110000000000000000000000001000000000430000000000000000000000000000003d8000000000000000000000,0x28a1448a1c50c1f4000000000000000000000040100000000003000000000000000000000000000000000000000000000000000000,0x4cb1440a1c50c209000000000000000000000200100004080000000000000000000000000000000000000000000000000000000000,0x132c5142891440a1c50c1fb000000000000000000000000000044080000000000000000000000000000000000000000000000000000000000,0x1450a2450c261000000000000000000000000000104080093000000000000000000000000000000000000000000000000000000,0x1450a2450c10f000000000000000000000000000000000099000000000000000000000000000000000000000000000000000000,0x137075200a000000000000000000000000000000000089000000000000000000000000000000000000000000040000000000]) (.rows [0x53c2e90040a709b42fd17f8bf801c4dd0048dec9b600a000000000000000000000000000004080080000000000000000000000000000000000000000000040000000000,0xa285121fd000000000000000000000000000004080213000000000000000000000000000000000000000000000000000000,0xa785d20081bd80289be3740000000000000000000000000000040800020000000000000000000000000000000000000000000c0000000000,0x9c04de000000000000000000000000000004080002000000000000000000000000000000000000000000040000000000,0x1440a1c50c0b2000000000000000000000024000000000000000000080000000000000000000000000000000000000000000000,0x1440a1c50c0b1000000000000000000000084000000000000000000080000000000000000000000000000000000000000000000,0xe0080042023165938c9c4011000000000000000000000004000000000000000000080000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x9964e4000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000,0x9ca010000000000000000000000000000000000000000000000000000000000000000000003f00000000000000000000,0x50c141000000000000000000000201000004080000000000000000000000000000000000000000000000000000000000,0x132c5142891440a1c50c1b7000000000000000000000202000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c0b3000000000000000000000200200000000000000000080000000000000000000000000000000000000000000000,0x9964e9000000000000000000000200200000000000000000000000000000000000000000000000000000000000000000,0xa28512179000000000000000000000100400000000003000000000000000000000000000000000000000000000000000000]) (.rows [0x1440a1c50c024000000000000000000000000000000000000000000580000000000000000000000000000000000000000000000,0x9964ec000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000,0x1440a1c50c16e000000000000000000000011000000000000000000980000000000000000000000000000000000000000000000,0x1440a1c50c11c000000000000000000000011000000000000000000280000000000000000000000000000000000000000000000,0x4ef00113b09dc003000000000000000000000011000000000000000000080000000000000000000000000000000000000000000000,0x4cb2720be09e0010000000000000000000000010000000000000000000000000000000000000000000002e00000000000000000000,0x28a1448a1c50c129000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000]))))
private def proofData11 : Table ℕ := (.cat 28 (.cat 14 (.cat 7 (.rows [0xbd89e44f1000000000000000000000010000000000000000000000000000000000000000000000a00000000000000000000,0x132c5142891440a1c50c1f0000000000000000000000010200000000000000000100000000000000000000000000000000000000000000000,0xbd49e84f3000000000000000000000010000000000000000000100000000000000000000000000000000000000000000000,0xa1c50c197000000000000000000000080400004080000000000000000000000000000000000000000000000000000000000,0xa285121db000000000000000000000008200004080000000000000000000000000000000000000000000000000000000000,0x1440a1c50c170000000000000000000000202000000000000000000980000000000000000000000000000000000000000000000,0x4ec00180889f00110000000000000000000000020000000000000000001800000000000000000000001f0000000000000000000000]) (.rows [0x9964f90000000000000000000000020000000000000000001000000000000000000000001f0000000000000000000000,0x4e614d0a585ae28d000000000000000000000020000000000001000000000000000000000000000000213700000000000000000000,0x1440a1c50c0b4000000000000000000000022000000000000000000080000000000000000000000000000000000000000000000,0x9964fc000000000000000000000022000000000000000000000000000000000000000000000000000000000000000000,0xa785d200818413f41be4fb000000000000000000000020000004080000000000000000000000000000000000210500000000000000000000,0x1450a2450c1b1000000000000000000008100800000000000000000000000000000000000000000000000000000000000000000,0x50c1f6000000000000000000002100200004080000000000000000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x2728c30a00010000000000000000000002100000004080000000000000000000000000000000000003500000000000000000000,0xa785d20081890c545705012730a6852c2d718681b89fe012000000000000000000000100000004080000000000000000000000000000000000210500000000000000000000,0xa785d2008070838c56e4e614d0a585ae2d3000000000000000000000040000004080000000000000000000000000000000000210500000000000000000000,0x5864e6000000000000000000000080000000000000000000000000000000000000000000002f00000000000000000000,0xf8b1c584504000000000000000000000080000000000000000000000000000000000000000000000500000000000000000000,0xa0a50328113f80224fa00f13dc9cc29a15501c05522a8000000000000000000000000000004080000000000100000000000000000000000210500000000000000000000,0xa28512204000000000000000000000000000004080119000000000000000000000000000000000000000000000000000000]) (.rows [0x28a1448a1c50c26e000000000000000000000000000104080129000000000000000000000000000000000000000000000000000000,0x132c5142891440a1c50c269000000000000000000000000000004080219000000000000000000000000000000000000000000000000000000,0x53c2e9004142475000a000000000000000000000000000004080208000000000000000000000000000000000000000000040000000000,0x50a0059420a0e00a0000000000000000000000000001040800090000000000000000000000000000000000000000000c0000000000,0xa28512203000000000000000000000000000004080249000000000000000000000000000000000000000000000000000000,0x53c2e90040eaca1800b000000000000000000000000000004080048000000000000000000000000000000000000000000080000000000,0x132c5142891440a1c50c26b0000000000000000000000000000040800c9000000000000000000000000000000000000000000000000000000]))) (.cat 14 (.cat 7 (.rows [0xa1c50d000000000000000000000000000004080049000000000000000000000000000000000000000000000000000000,0xa785d200817e8bfc9b42fe007143c9ba50b000000000000000000000000000004080008000000000000000000000000000000000000000000000000000000,0x53c2e90040a70a2000927a94189ec30315d8a785d200827a93b40064e12758dc86de011005932c5142891440a1c50c27b000000000000000000000000000004080000000000100000000000000000000000200100000000000000000000,0x14445c84ea2740c989ce4e6000000000000000000000000000004080000000000100000000000000000000000000100000000000000000000,0xe9c01a3a500000000000000000000000000000000000000000000000000000000000000000000000001d200000000000000,0x4cb1440a1c50c274000000000000000000000408200028400000000000000000000000000000000000000000000000000000000000,0x28a1448a1c50c278000000000000000000000808200028400000000000000000000000000000000000000000000000000000000000]) (.rows [0xa1c50c25c000000000000000000000808200108400000000000000000000000000000000000000000000000000000000000,0xa1c50c25d000000000000000000000408200108400000000000000000000000000000000000000000000000000000000000,0x145ca2c01200000000000000000000000820010840000000000000000000000000000000001f000000000000000000000000,0x5142891440a1c50c27a000000000000000000004008200008400000400000000000000000000000000000000000000000000000000000,0x1450a2450c270000000000000000000008008200008400000400000000000000000000000000000000000000000000000000000,0x1468a325180071454a280120000000000000000000000082000084000004000000000000000000000000000130000002c0000000000000000,0xa2450c233000000000000000000002008200008400000000000000000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x4cb1440a1c50c264000000000000000000000008200208400000000000200000000000000000000000000000000000000000000000,0x132c5142891440a1c50c257000000000000000000001008200000000000400000000000000000000000000000000000000000000000000000,0x132c5142891440a1c50c256000000000000000000010008200000000000400000000000000000000000000000000000000000000000000000,0x1440a1c50c208000000000000000000000008400008400000000000080000000000000000000000000000000000000000000000,0x9964e400f0088a40010000000000000000000000008000008400000000000000000000000000000000000000b00000000000000000000,0x132c5142891440a1c50c260000000000000000000000008100008400000000000000000000000000000000000000000000000000000000000,0x61a3f400000000000000000000010080000000000000000000000000000000000000000d400000000000000000000000]) (.rows [0x2728c481a6010000000000000000000000100000008400000000000000000000000000000000000000f00000000000000000000,0xa285121dc000000000000000000000042000008400000000000000000000000000000000000000000000000000000000000,0xa1c50c194000000000000000000000020100008400000000000000000000000000000000000000000000000000000000000,0x132c9c830827e036ca4c010000000000000000000000020000008400000000000000000000000000000000000000c00000000000000000000,0xa1c50c195000000000000000000000080400008400000000000000000000000000000000000000000000000000000000000,0x132c5c82bb18194a0a40011000000000000000000000000400008400000000000000000000000000000000000110000000000000000000000,0xa525270088ae4a4a4e6000000000000000000000000000008400000000000000000000000000000000000398b00000000000000000000]))))
private def proofData12 : Table ℕ := (.cat 28 (.cat 14 (.cat 7 (.rows [0x29494a803e504000000000000000000000000000008400000000000000000000000000000000000318b00000000000000000000,0x9e652929593a01b44e6000000000000000000000000000008400000000000000000000000000000000000108b00000000000000000000,0x52c292132c5142891440a1c50c25e000000000000000000000000000008400000000000000000000000000000000000008b00000000000000000000,0x52714601b00d029a1c88a5451c012000000000000000000000020000008400000000000000000000000000000000000210400000000000000000000,0x4cb1440a1c50c1d5000000000000000000002040800000000000000000200000000000000000000000000000000000000000000000,0x14a8a340223d800000000000000000000000080000000000000000000000000000000000000000f398000000000000000000000,0xa5451a2f516114c002252f00000000000000000000000080000000000000000020000000000000000000000d308000000000000000000000]) (.rows [0x28a1448a1c50c19a000000000000000000000040100000000000400000000000000000000000000000000000000000000000000000,0xa78a64008000000000000000000000040100000000000000000000000000000000000000000000000000000001000000000,0xa285121d9000000000000000000000040200008400000000000000000000000000000000000000000000000000000000000,0xb1c6104ea18a8348a68011000000000000000000000000200008400000000000000000000000000000000000008000000000000000000000,0x14d4a6652d14d0e445aa531000000000000000000000040000008400000000000200000000000000000000000318000000000001000000000,0x4cb1440a1c50c118000000000000000000000010400000000000000000200000000000000000000000000000000000000000000000,0x15d8c0ca6e011000000000000000000000000400000000000000000200000000000000000000000388000000000000000000000])) (.cat 7 (.rows [0x29a8b1058452d000000000000000000000080000008400000000000000000000000000000000000008000000000000000000000,0x53929c14d8a5c011000000000000000000000000000008400000000000200000000000000000000000318000000000001000000000,0x14e4a6a53829d13c85ea4f1000000000000000000000000000008400000000000200000000000000000000000308000000000001000000000,0x29a8b8864c52d000000000000000000000200000008400000000000000000000000000000000000008000000000000000000000,0x14d4a7853b00e94b45ea29a1c88b5852a523000000000000000000000000000008400000000000200000000000000000000000008000000000001000000000,0xa2851213b000000000000000000000000000008400003000000000000000000000000000000000000000000000000000000,0x4cb1440a1c50c245000000000000000000000200100008400000000000600000000000000000000000000000000000000000000000]) (.rows [0x4cb1440a1c50c247000000000000000000000040100008400000000000600000000000000000000000000000000000000000000000,0x132c5142891440a1c50c265000000000000000000000040100000000009000000a00000000000000000000000000000000000000000000000,0xa2851224f000000000000000000000008200008400009000000000000000000000000000000000000000000000000000000,0x29115087e6521000000000000000000000008000008400009000000000000000000000000000000000000000000000000000000,0x54327994b403a2c42930b88a82011000000000000000000000000000008400009000000a00000000000000000000000000a00000000000000000000,0x17a8c985ae29a1c88a54a62523000000000000000000000000800000400001000000200000000000000000000000008000000000000000000000,0x2a19514a884f3296800c03a2c42a01498a7e011000000000000000000000000000008400009000000200000000000000000000000000200000000000000000000]))) (.cat 14 (.cat 7 (.rows [0x132c5142891440a1c50c22f000000000000000000000000000000000243000000a00000000000000000000000000000000000000000000000,0x4cb1440a1c50c11d000000000000000000000000000004080000000000600000000000000000000000000000000000000000000000,0x53c2e90040a70a900032868024a8e370000000000000000000000000000004080040000000200000000000000000000000000000000000080000000000,0x29e17480205384da17e8bfc5fc00e2a4938001250b000000000000000000000000000004080000000000200000000000000000000000000000000000080000000000,0x14f00606dc00d174802053854a26f14386e4009000000000000000000000000000000080000000000200000000000000000000000000000011000000000000000,0x50c062000000000000000000000000000204400000000000000000000000000000000000000000000000000000000000,0xf10a9800c000000000000000000000000000204000000000000000000000000000000000000000000000980000000000000]) (.rows [0x1440a1c50c076000000000000000000000000000010400000000000080000000000000000000000000000000000000000000000,0x4cb00d8a90a9c00c000000000000000000000000000010000000000000000000000000000000000000000000000180000000000000,0xa9e29f000000000000000000000000000010000000000000000000000000000000000000000000000100000000000000,0x132c5142891440a1c50c176000000000000000000000000000001080000000000000000000000000000000000000000000000000000000000,0xa28512059000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000,0x325522a88030a9e3f0000000000000000000000000000001000000000000000000000000000000000000000000000100000000000000,0xaa65502a5806874654d0060f207784d0000000000000000000000000000004000000000000200000000000000000000000000000000100000000000000])) (.cat 7 (.rows [0x7663a7000000000000000000000000000000800009000000000000000000000000000000000000011000000000000000,0x154caa05552aa152c74a00c006950ca8c535000000000000000000000000000000000009000000200000000000000000000000000000000300000000000000,0x132c5142891440a1c50c175000000000000000000000000000008800000000000000000000000000000000000000000000000000000000000,0x2a99540a9655426b144caae00c14e1558a7c009000000000000000000000000000000000001000000200000000000000000000000000000000100000000000000,0x1440a1c50c131000000000000000000000000000084400000000000080000000000000000000000000000000000000000000000,0x9a200c2658124ab200d000000000000000000000000000080000000000000000000000000000000000000000000011b80000000000000,0x50c05f000000000000000000000000000048400000000000000000000000000000000000000000000000000000000000]) (.rows [0xaa655014f152caa84d6289955c01855b2ad156001053d2910fcca4251f28f1474a3851b000000000000000000000000000000000000000000200000000000000000000000000000000100000000000000,0x4cb1440a1c50c1bd000000000000000000000000000108200000000000900000000000000000000000000000000000000000000000,0x14a94c00dc01200000000000000000000000080000000000000000000000000000000000000000fa98000000000000000000000,0xa545ea28d2af0c305a001100000000000000000000000080000000000000000000000000000000000000000da88000000000000000000000,0x72630d000000000000000000000800800000400000000000000000000000000000000000200000000000000000000000,0x53c29c94d49e652d00e9498a66011000000000000000000000000000008400000000000000000000000000000000000008800000000001000000000,0x132c5142891440a1c50c228000000000000000000000040100000000001000000100000000000000000000000000000000000000000000000]))))
private def proofData13 : Table ℕ := (.cat 28 (.cat 14 (.cat 7 (.rows [0x53c29c94d49e652d00e9588a4c011000000000000000000000000000008400001000000100000000000000000000000008800000000000000000000,0x53c29c958c5ea56016b8a68abe391000000000000000000000000000008400001000000100000000000000000000000008000000000000000000000,0x1f99488a4251c2ad947ca3c51b000000000000000000000008000008400000400000000000000000000000000000000000280000000000000000,0xa78aca00814e14f8a86009000000000000000000000008000008400000000000000000000000000000000000000000280000000000000000,0x132c5142891440a1c50c23e000000000000000000000000000208400000000000900000000000000000000000000000000000000000000000,0x5571b71540aa655c00113b400600c2ad159cacc53929e1590ac256017a8a6872255f1470b585aa011000000000000000000000000000008000000000000000000000000000000000000000000000300000000000000,0x2a815700044ed00195a07903c52ae810477400e000000000000000000000000000008000000000000000000000000000000000000000000000100000000000000]) (.rows [0x14f154caa05691d395700045131d180305d200814e14400125122708a785d200817e8bfc9b42fe00700745882f815613649b04d7000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000,0x5532a815a4ad43c81e293589a44d0000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000,0x9964f0000000000000000000000011000000000000000000000000000000000000000000000000000000000000000000,0x17c15b05ec4f217a93d49cc0022b5933c998003000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000,0x1440a1c50c1d7000000000000000000000a00800000000000000000180000000000000000000000000000000000000000000000,0x1440a1c50c246000000000000000000000010400001100000000000980000000000000000000000000000000000000000000000,0x1440a1c50c20a000000000000000000000008400001100000000000080000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0x4ec0018b9057630306e95c0ade011000000000000000000000000400001100000000000180000000000000000000000100000000000000000000000,0x2659390ae24f900893a466001016d81b45b229016d0b60adc0120000000000000000000000000000011000044000001000000000000000000000001f8100000000000000000000,0xa28512275000000000000000000000201000001100112400000000000000000000000000000000000000000000000000000,0x5142891440a1c50c2540000000000000000000000000000011000c2400000000000000000000000000000000000000000000000000000,0x56b2ba0d886b000b000000000000000000000000000001000042400000000000000000000000000000000000000000000000000000,0x132c5142891440a1c50c27f000000000000000000000201000001100022400000000000000000000000000000000000000000000000000000,0x28a1448a1c50c128000000000000000000000021000000000000000000000000000000000000000000000000000000000000000000]) (.rows [0xa285121d8000000000000000000000008200001100000000000000000000000000000000000000000000000000000000000,0x996570000000000000000000000008400001100000000000000000000000000000000000000000000000000000000000,0x2b580780445791ea0f54af04e6000000000000000000000008000001000000000000000000000000000000000000000000000000000000000000,0xa785ce008000000000000000000000000000000000008000000000000000000000000000000000000000000001000000000,0xad637d000000000000000000000000000001000001000000000000000000000000000000000000000000000000000000,0x53c56d2be0020af657a2bb8ae46600092b595d8aea00a1b38da0ae600b000000000000000000000001000001000000000000000000000000000000000000080000000000000000000000,0x132c5142891440a1c50c199000000000000000000000000000000000002400000900000000000000000000000000000000000000000000000]))) (.cat 14 (.cat 7 (.rows [0x28a1448a1c50c1f1000000000000000000000100400000000004400000000000000000000000000000000000000000000000000000,0x28a1448a1c50c1f2000000000000000000000100400000000002400000000000000000000000000000000000000000000000000000,0xa28512137000000000000000000000000000008100009000000000000000000000000000000000000000000000000000000,0xad6017000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000,0xad63a4000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000,0xad65832c10a745384eb0048df0b0200d000000000000000000000100400000000001000000000000000000000000000000000000000000000000000000,0xa78b080081739600afe009000000000000000000000100400000000000000000000000000000000000000000000000000000000000000000]) (.rows [0x56b2c28c5462401d15c14149cc2f51930f5053430d1860b589fe55e000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000,0xad65862b695f0af42c407214cc5c4011000000000000000000000000100001000000000000000000000000000000000000000000000000000000000000,0xad656d2c315e86103dc000000000000000000000000200001000000000000000000000000000000000000000000000000000000000000,0x28a1448a1c50c244000000000000000000000000000008100243000000000000000000000000000000000000000000000000000000,0xa28512227000000000000000000000042000000000213000000000000000000000000000000000000000000000000000000,0x56b1b98dd8b1400b000000000000000000000042000000000013000000000000000000000000000000000000000000000000000000,0xad629c2c080246f658b0050dc8b12370000000000000000000000042000008000001000000000000000000000000000000000000000000000000000000])) (.cat 7 (.rows [0xa1c50c198000000000000000000000040100008100000000000000000000000000000000000000000000000000000000000,0xa285121df000000000000000000000040200008100000000000000000000000000000000000000000000000000000000000,0x56b2c315b458e30827516381b2011000000000000000000000000200008000000000000000000000000000000000000000000000000000000000000,0xa28512138000000000000000000000000000008100004400000000000000000000000000000000000000000000000000000,0x1450a2450c189000000000000000000000000000008100002400000000000000000000000000000000000000000000000000000,0xa78ad657b0041644b20009000000000000000000000000000008000000000000000000000000000000000000000000000000001000000000,0x1618ada56b2c9163c5720112c696309cc29a16b84980d255f0000000000000000000000000000080000000000000000000000000000000000002a8400000000000000000000]) (.rows [0x2b58b101c4505000000000000000000000080000008000000000000000000000000000000000000000000000000000000000000,0xa285121e1000000000000000000000201000008100000000000000000000000000000000000000000000000000000000000,0x2b5963c5c82e22740c98b2a4e6000000000000000000000200000008000000000000000000000000000000000000000000000000000000000000,0x996571000000000000000000000000400001100000000000100000000000000000000000100000000000000000000000,0xad629d000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000,0x15acada32614d14bc24c06916a95ac7a82961610048abc06d000000000000000000000040800000000000000000200000000000000000000000000000000000000000000000,0xa28512250000000000000000000000008400008100003000000000000000000000000000000000000000000000000000000]))))
private def proofData14 : Table ℕ := (.cat 12 (.cat 6 (.rows [0x1618ad656d2c9163ca7059327e8378aee4fb000000000000000000000000000008000000000000200000000000000000000000288000000000000000000000,0x15acb1e59214e16040125962ca166c03c0222cd0f5070a4e6000000000000000000000000000008000000000000200000000000000000000000000000000000000000000000,0xb305822c19618ada59c00695e864c29a14b166402228f000000000000000000000000800000000000000000200000000000000000000000080000000000000000000000,0xb305822c195acb0c56d2ce0034b1057a28295f4b3a4e627e93a01aa011000000000000000000000000000000000000000000200000000000000000000000000500000000000000000000,0x5832c11660b0c56b2ce0034af45872cf0b90a700dd000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000,0xb3e002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100]) (.rows [0x5a02c315b4b065822cc15ac5c82bb2cb804401a0e2000000000000000000000000400000000000000000000000000000000000000000028000000000000000000000,0x2d09658b28593000000000000000000000000000008000000000000000000000000000000000000028000000000000000000000,0xb404ed000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000,0xb46003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800,0x5832c11660ad601e0110f50af400d2c796485385810048e14b344e6000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000,0x1694ad656d2c31680b4829e2cc1608b065a12d10034af85882c395ec0105052bf15f401257206a939864c29a09301a45aa55f000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000])) (.cat 6 (.rows [0x5a62b68a6852c28f000000000000000000000000800000000000000000000000000000000000000000200000000000000000000000,0xb4c4fd000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000,0xb4c308000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000,0xb4c303000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000,0xb4c577000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000,0xb4c56b2d416a4b545ab2cb03789cc5a7000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000]) (.rows [0x5ac2cc1608b0600d000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000,0xb5a587000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000,0xb5c5ab2d516a4b504e6000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000,0xb5e326000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000,0x16bcb605a7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000])))
private def proofData : Table ℕ := (.cat 448 (.cat 224 (.cat 112 (.cat 56 proofData0 proofData1) (.cat 56 proofData2 proofData3)) (.cat 112 (.cat 56 proofData4 proofData5) (.cat 56 proofData6 proofData7))) (.cat 224 (.cat 112 (.cat 56 proofData8 proofData9) (.cat 56 proofData10 proofData11)) (.cat 112 (.cat 56 proofData12 proofData13) proofData14)))
private def gr := mkGraph ini 650 proofData
private abbrev rtG := verifies gr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData0 : proofData0.Indexed (fun i x => rtG i x=true) 651 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData1 : proofData1.Indexed (fun i x => rtG i x=true) 707 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData2 : proofData2.Indexed (fun i x => rtG i x=true) 763 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData3 : proofData3.Indexed (fun i x => rtG i x=true) 819 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData4 : proofData4.Indexed (fun i x => rtG i x=true) 875 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData5 : proofData5.Indexed (fun i x => rtG i x=true) 931 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData6 : proofData6.Indexed (fun i x => rtG i x=true) 987 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData7 : proofData7.Indexed (fun i x => rtG i x=true) 1043 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData8 : proofData8.Indexed (fun i x => rtG i x=true) 1099 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData9 : proofData9.Indexed (fun i x => rtG i x=true) 1155 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData10 : proofData10.Indexed (fun i x => rtG i x=true) 1211 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData11 : proofData11.Indexed (fun i x => rtG i x=true) 1267 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData12 : proofData12.Indexed (fun i x => rtG i x=true) 1323 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData13 : proofData13.Indexed (fun i x => rtG i x=true) 1379 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem wproofData14 : proofData14.Indexed (fun i x => rtG i x=true) 1435 := by
  repeat' first | apply And.intro | exact Table.scanned rtG _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem checked : proofData.Indexed (fun i x => rtG i x=true) 651 := ⟨⟨⟨⟨wproofData0,wproofData1⟩,⟨wproofData2,wproofData3⟩⟩,⟨⟨wproofData4,wproofData5⟩,⟨wproofData6,wproofData7⟩⟩⟩,⟨⟨⟨wproofData8,wproofData9⟩,⟨wproofData10,wproofData11⟩⟩,⟨⟨wproofData12,wproofData13⟩,wproofData14⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem certificate (t : ℕ) (ht : 71 ≤ 1+2*t) (hm : t%72=21) : Has (1+2*t) := by
  by_contra no
  have ok := verified ini 650 proofData checked
  have done := Graph.sound gr (fun j => assignment t (original j)) 0 (inputs t ht hm no) ok 1457 0
  have empty : gr.read 0 1457=⟨0,0⟩ := by decide +kernel
  rw [empty] at done
  exact Mask.empty_false _ done

theorem bounded (n : ℕ) (hn : 71 ≤ n) (h₁ : n%16=11) (h₂ : n%9=7) : Has n := by
  have e : n=1+2*(n/2) := by omega
  have h := certificate (n/2) (by omega) (by omega)
  rwa [← e] at h

end Odd43

theorem OMA.solution : OMA.R_oeis_a336344_R1_H1_R1.H3 := by
  intro n hn h₁ h₂
  obtain ⟨k,hk,hkn,hg,hc,_⟩ := Odd43.bounded n hn h₁ h₂
  exact ⟨k,hk,hkn,hg,hc⟩
