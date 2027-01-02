module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunArr
public import ProverX64V3Clmul.KeccakGkr.RowsSums.TermsSpec

/-!
# Walks over an inlined product (x86-64)

A walk names the limbs of the elements `el 0`, `el 1`, ... by the variables from `100` on, and the words of its start by variables from `200` on, whose terms (`RowsSums.nf`) are in a table. `pm` checks a leaf: registers with given terms, registers
whose terms go into a table, and registers with the limbs of `el 0 * el 1 + ...`. `Went.pm_ok` gives their values.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.FieldE (F192 mul)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- The variables of a walk: the named limbs `b`, the words of the table `T`, and `f`. -/
def gv (f b : Nat → BitVec 64) (T : Tab) (g : Nat) : BitVec 64 := if 100 ≤ g ∧ g < 172 then b (g - 100) else match List.lookup g T with
  | some l => den b l
  | none => f g

/-- Limb `k` of `x * y + z`, by the elements' names. -/
def limT (xs ys zs : List Nat) (k : Nat) : List Term := redT xs ys k ++ zs.map fun z ↦ (0, .v (3 * z + k))

/-- The word `s` is limb `k` of `el 0 * el 1` and the sum of the elements `zs`. -/
def isL (e : Tab) (zs : List Nat) (k : Nat) (s : Sym) : Bool := match nf (look e) s with
  | some l => decide (addT l (limT [0] [1] zs k) = [])
  | none => false

/-- The word `s` has the terms of `g` in the table `T`. -/
def okT (e T : Tab) (g : Nat) (s : Sym) : Bool := decide (172 ≤ g) && match nf (look e) s, List.lookup g T with
  | some l, some l' => decide (l = l')
  | _, _ => false

/-- The terms of the two words of each register of `vo`, under the names `g` and `g + 1`. -/
def tabOf (e : Tab) (vo : List (Nat × RegMm)) (S : SState) : Tab := vo.flatMap fun p ↦ match S.vreg p.2 with
  | some [a, b] => [(p.1, (nf (look e) a).getD []), (p.1 + 1, (nf (look e) b).getD [])]
  | _ => []

/-- **The check of a leaf.** -/
def pm (rv : List (RegMm × List Sym)) (e : Tab) (vo : List (Nat × RegMm)) (T : Tab) (zs : List Nat) (lv : List RegMm) (lr : List Reg64) (S : SState) : Bool :=
  nrm [] rv S && vo.all (fun p ↦ match S.vreg p.2 with
    | some [a, b] => okT e T p.1 a && okT e T (p.1 + 1) b
    | _ => false) && lv.all (fun r ↦ match S.vreg r with
    | some [a, b] => isL e zs 0 a && isL e zs 1 b
    | _ => false) && lr.all fun r ↦ match S.reg r with
    | some s => isL e zs 2 s
    | none => false

/-- `el 0 * el 1` and the sum of the elements `zs`. -/
def prodE (el : Nat → F192) (zs : List Nat) : F192 := (mul (sumE el [0]) (sumE el [1])).add (sumE el zs)

end

public section

theorem gv_ok {f b : Nat → BitVec 64} {T : Tab} (g : Nat) (l : List Term) (h : look T g = some l) : gv f b T g = den b l := by
  unfold look at h
  unfold gv
  split at h
  · next hc =>
    cases h
    rw [ite_eq_left hc, den_cons]
    simp [opV, den, Atom.val]
  · next hc =>
    rw [ite_eq_right hc, h]

theorem den_limT {el : Nat → F192} (xs ys zs : List Nat) {k : Nat} (hk : k < 3) :
    den (limbN el) (limT xs ys zs k) = limb ((mul (sumE el xs) (sumE el ys)).add (sumE el zs)) k := by
  rw [limT, den_append, den_redT _ _ hk, limb_add]
  congr 1
  rw [← xorN_limbs hk, limbs]
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.map_cons, den_cons, ih]
    simp [opV, Atom.val, xorN]

theorem isL_sound [Kraken.Labels] {env : Env} {el : Nat → F192} {f : Nat → BitVec 64} {e : Tab} (he : env.vars = gv f (limbN el) e) {zs : List Nat} {k : Nat} (hk : k < 3) {s : Sym} (h : isL e zs k s = true) :
    s.eval env = limb (prodE el zs) k := by
  unfold isL at h
  split at h
  · next l hl =>
    rw [nf_sound (b := limbN el) (fun g l h ↦ by rw [he]; exact gv_ok g l h) hl, eq_of_addT (of_decide_eq_true h)]
    exact den_limT _ _ _ hk
  · cases h

theorem okT_sound [Kraken.Labels] {env : Env} {el : Nat → F192} {f f' : Nat → BitVec 64} {e T : Tab} (he : env.vars = gv f (limbN el) e) {g : Nat} {s : Sym} (h : okT e T g s = true) :
    s.eval env = gv f' (limbN el) T g := by
  unfold okT at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hg, h⟩ := h
  have hg := of_decide_eq_true hg
  split at h
  · next l l' hl hl' =>
    obtain rfl := of_decide_eq_true h
    rw [nf_sound (b := limbN el) (fun g l h ↦ by rw [he]; exact gv_ok g l h) hl]
    unfold gv
    rw [ite_eq_right (by omega), hl']
  · cases h

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st st' : MachineState}

/-- **The values of a checked leaf.** -/
theorem Went.pm_ok {env : Env} {T : To} (W : Went k c lines bl sp' pf' pv σc env T st st') {rv : List (RegMm × List Sym)} {e e' : Tab} {vo : List (Nat × RegMm)} {zs : List Nat} {lv : List RegMm} {lr : List Reg64} (hT : T.more = pm rv e vo e' zs lv lr)
    {el : Nat → F192} {f : Nat → BitVec 64} (he : env.vars = gv f (limbN el) e) :
    (∀ p ∈ rv, Lanes (st'.data.zmms.get512 p.1) (p.2.map (·.eval env))) ∧ (∀ f' : Nat → BitVec 64, ∀ p ∈ vo, Lanes (st'.data.zmms.get512 p.2) [gv f' (limbN el) e' p.1, gv f' (limbN el) e' (p.1 + 1)]) ∧
      (∀ r ∈ lv, Lanes (st'.data.zmms.get512 r) [limb (prodE el zs) 0, limb (prodE el zs) 1]) ∧ ∀ r ∈ lr, NativeRustcX64.reg st'.data r = limb (prodE el zs) 2 := by
  obtain ⟨S, hm, h⟩ := W.raw
  rw [hT] at h
  simp only [pm, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun p hp ↦ ?_, fun f' p hp ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have h5 := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h1).2 _ hp)
    obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp h5
    have h6 := lanes_of_ok (hm.vregs p.1 u hu)
    rw [← e, List.map_map, show (fun s : Sym ↦ s.eval env) ∘ Sym.hl = fun s ↦ s.eval env from funext fun s ↦ hl_eval s]
    exact h6
  · have h5 := h2 p hp
    split at h5
    · next a b hu =>
      rw [Bool.and_eq_true] at h5
      have h6 := lanes_of_ok (hm.vregs _ _ hu)
      simp only [List.map_cons, List.map_nil] at h6
      rwa [okT_sound (f' := f') he h5.1, okT_sound (f' := f') he h5.2] at h6
    · cases h5
  · have h5 := h3 r hr
    split at h5
    · next a b hu =>
      rw [Bool.and_eq_true] at h5
      have h6 := lanes_of_ok (hm.vregs _ _ hu)
      simp only [List.map_cons, List.map_nil] at h6
      rwa [isL_sound he (by decide) h5.1, isL_sound he (by decide) h5.2] at h6
    · cases h5
  · have h5 := h4 r hr
    split at h5
    · next s hu => exact (hm.regs _ _ hu).trans (isL_sound he (by decide) h5)
    · cases h5

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
