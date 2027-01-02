module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Obj
import ProverAsm.Heavy

/-!
# A walk over parts of the run's objects (x86-64)

- `Ob`: `n` bytes of an object from its byte `o`;
- `walkO`: a walk that writes the parts `w` and reads the parts `r`. What it needs of the regions follows from the objects' names; it keeps every object that it does not write in.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt scratchBlocks)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Rows (lf)
open Round (AtOk)

@[expose] public section

/-- **A part of an object**: `n` bytes of `b` from its byte `o`. -/
structure Ob where
  b : Region
  o : Nat
  n : Nat

def Ob.reg (x : Ob) : Region := (x.b.1 + BitVec.ofNat 64 x.o, x.n)

/-- The environment of a walk over parts of objects. -/
abbrev oE [Host] (m : MachineData) (c : LCall) (fx : List Fx) (w r : List Ob) (j : Nat) : Env := sE m c fx (w.map Ob.reg) (r.map Ob.reg) (Host.addrOf j).toBitVec

end

public section

theorem allOf_of {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → AllOf P l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (List.mem_cons_self ..), allOf_of fun x hx ↦ h x (List.mem_cons_of_mem _ hx)⟩

theorem regionsOk_ob : ∀ {l : List Ob}, RegionsOk (l.map (·.n)) (l.map Ob.reg)
  | [] => trivial
  | _ :: _ => ⟨rfl, regionsOk_ob⟩

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData}

/-- An object that a walk may write in: a block of the run, or the scratch's. -/
theorem KeptB.of_w {b : Region} (h : b ∈ bl ∨ b ∈ scratchBlocks c.tb c.pdb) : KeptB c bl b :=
  h.imp id fun h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))

omit [Kraken.Labels] in
theorem ours_of_w {b : Region} (h : b ∈ bl ∨ b ∈ scratchBlocks c.tb c.pdb) {q : BitVec 64} (hq : InRange b.1 b.2 q) : Ours c bl q :=
  h.elim (fun h ↦ .inr ⟨b, h, hq⟩) fun h ↦ .inl (.inr ⟨b, h, hq⟩)

end

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s0 : MachineState} {M : MachineState → Prop}

/-- **A walk over parts of objects.** -/
theorem walkO (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) {i : Nat} {st : MachineState} (h : AtL k c lines bl sp pf pv σ i st) {cuts : List Nat} (j : Nat) {fx : List Fx} (w r : List Ob) {nw : Nat}
    {kn : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)} {vr : List RegMm} {vs : List (RegMm × List Sym)} {wds : List Write} {bd : List (Sym × Nat)} {Ts : List To}
    (hw : ∃ lv, run ProverProveLayer.code jumpTargets cuts i (sS fx (w.map (·.n)) (r.map (·.n)) kn al vr vs wds bd) = some lv ∧ lv.all (fun lf ↦ Ts.any (·.ok lf)) = true)
    (hT : (fx.all Fx.okB && Ts.all (toOk fx.length nw j)) = true) (hnw : w.length = nw) (hwo : ∀ x ∈ w, (x.b ∈ bl ∨ x.b ∈ scratchBlocks c.tb c.pdb) ∧ 0 < x.n ∧ x.o + x.n ≤ x.b.2)
    (hro : ∀ x ∈ r, KeptB c bl x.b ∧ 0 < x.n ∧ x.o + x.n ≤ x.b.2) (hww : w.Pairwise fun a b ↦ a.b ≠ b.b) (hwr : ∀ a ∈ w, ∀ b ∈ r, a.b ≠ b.b)
    (hk : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (oE st.data c fx w r (k + j))) kn)
    (hal : AllOf (fun p ↦ p.1.eval (oE st.data c fx w r (k + j)) = (oE st.data c fx w r (k + j)).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hv : AllOf (fun p ↦ VecOk (oE st.data c fx w r (k + j)) p.2 (st.data.zmms.get512 p.1)) vs)
    (hwd : AllOf (fun w' : Write ↦ ∀ i < w'.n, st.data.dmem.get? ((oE st.data c fx w r (k + j)).base w'.r + BitVec.ofNat 64 (w'.off + i)) =
      some (NativeRustcX64.Sym.byteOf (w'.v.eval (oE st.data c fx w r (k + j))) i)) wds)
    (hb : AllOf (fun p ↦ (p.1.eval (oE st.data c fx w r (k + j))).toNat < p.2) bd)
    (cont : ∀ T ∈ Ts, ∀ st', Went k c lines bl sp pf pv σ (oE st.data c fx w r (k + j)) T st st' → Base c lines bl sp pf pv σ T.rsp st'.data →
      (∀ K, (∀ b ∈ K, KeptB c bl b ∧ ∀ x ∈ w, x.b ≠ b) → Eff c K ((0, 16) :: T.fr) st.data.dmem st'.data.dmem) → Goes k s0 M st') : Goes k s0 M st := by
  refine h.walkG hp he h.pc j (w := w.map Ob.reg) (r := r.map Ob.reg) hw (by rw [List.length_map, hnw]; exact hT) ⟨by simp, by simp⟩ (by rw [← List.map_append, ← List.map_append]; exact regionsOk_ob)
    (fun b hb ↦ ?_) (fun b hb ↦ ?_) ?_ (fun a ha b hb ↦ ?_) hk hal hv hwd hb fun T hT st' W b L ↦ cont T hT st' W b fun K hK ↦ walk_eff he h.run L (fun b hb ↦ (hK b hb).1) fun x hx ↦ ?_
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    obtain ⟨h1, h2, h3⟩ := hwo x hx
    exact ⟨(KeptB.of_w h1).sub he h.run h.rsp h.df h2 h3, fun q hq ↦ ours_of_w h1 (sub_in h3 hq)⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    obtain ⟨h1, h2, h3⟩ := hro x hx
    exact h1.sub he h.run h.rsp h.df h2 h3
  · refine List.pairwise_map.mpr (hww.imp_of_mem fun {a b} ha hb hne ↦ ?_)
    obtain ⟨a1, a2, a3⟩ := hwo a ha
    obtain ⟨b1, b2, b3⟩ := hwo b hb
    exact (KeptB.of_w a1).apartB he h.run h.rsp h.df (KeptB.of_w b1) hne a2 a3 b2 b3
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    obtain ⟨a1, a2, a3⟩ := hwo x hx
    obtain ⟨b1, b2, b3⟩ := hro y hy
    exact (KeptB.of_w a1).apartB he h.run h.rsp h.df b1 (hwr x hx y hy) a2 a3 b2 b3
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2, h3⟩ := hwo y hy
    exact ⟨y.b, KeptB.of_w h1, fun hb ↦ (hK _ hb).2 y hy rfl, fun q hq ↦ sub_in h3 hq⟩

/-- A walk with no part of an object. -/
theorem walk0 (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) {i : Nat} {st : MachineState} (h : AtL k c lines bl sp pf pv σ i st) {cuts : List Nat} (j : Nat) {fx : List Fx} {vr : List RegMm} {Ts : List To}
    (hw : ∃ lv, run ProverProveLayer.code jumpTargets cuts i (sS fx [] [] [] [] vr [] [] []) = some lv ∧ lv.all (fun lf ↦ Ts.any (·.ok lf)) = true) (hT : (fx.all Fx.okB && Ts.all (toOk fx.length 0 j)) = true)
    (cont : ∀ T ∈ Ts, ∀ st', Went k c lines bl sp pf pv σ (oE st.data c fx [] [] (k + j)) T st st' → Base c lines bl sp pf pv σ T.rsp st'.data →
      (∀ K, (∀ b ∈ K, KeptB c bl b) → Eff c K ((0, 16) :: T.fr) st.data.dmem st'.data.dmem) → Goes k s0 M st') : Goes k s0 M st :=
  walkO hp he h j [] [] (nw := 0) hw hT rfl (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial
    fun T hT st' W b E ↦ cont T hT st' W b fun K hK ↦ E K fun b hb ↦ ⟨hK b hb, fun _ h ↦ absurd h List.not_mem_nil⟩

end

/-! ## Values of a walk's start -/

section
variable [Kraken.Labels] {c : LCall} {m m' : MachineData} {fx : List Fx} {w r : List Region} {ret : BitVec 64}

/-- A word of a region. -/
theorem ld_eval {i : Nat} {b : Region} {o : Nat} {v : BitVec 64} (hi : (sE m c fx w r ret).regions[i]? = some b) (h : WordAt m.dmem (b.1 + BitVec.ofNat 64 o) 8 v.toNat) : (Sym.load i o 8).eval (sE m c fx w r ret) = v :=
  eval_load64 (env := sE m c fx w r ret) (r := i) (off := o) (by rw [Env.base_eq hi]; exact h)

/-- An element in a region, as the walk reads it. -/
theorem regL_at {el : Nat → ProverAsm.FieldE.F192} {x i : Nat} {y : E} {b : Region} (hi : (sE m c fx w r ret).regions[i]? = some b) (hy : el x = ProverAsm.Model.KeccakGkr.Callees.toF y) (h : ElemAt m.dmem b.1 y) :
    AtOk (sE m c fx w r ret) el [(.load i 0 8, [3 * x]), (.load i 8 8, [3 * x + 1]), (.load i 16 8, [3 * x + 2])] := by
  obtain ⟨h1, h2, h3⟩ := elem_words h
  refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
  · rw [ld_eval hi h1, Round.xorN_one]; exact ((Round.limbN_at el x 0 (by decide)).trans (by rw [hy]; rfl)).symm
  · rw [ld_eval hi h2, Round.xorN_one, Round.limbN_at el x 1 (by decide), hy]; rfl
  · rw [ld_eval hi h3, Round.xorN_one, Round.limbN_at el x 2 (by decide), hy]; rfl

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.walkO
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.regL_at
