module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Keep
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.At
import ProverAsm.Heavy

/-!
# Walks over the file's constants and vector registers, in the body of `prove_layer` (x86-64)

- `LRun.tableAt`: the bytes of a constant of the file, which the run keeps;
- `LSt.wfP`: an environment with more than one written region past the frame;
- `wS`, `wS_match`: a walk's start, from its regions, registers, words and vector registers.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt VecHdr)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Contract.Prove.Cut (Saved)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (scratchBlocks not_unm_of_isSome)
open ProverX64V3Clmul.Trace (writesIn)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)
open ProverAsm.Contract.Bus.Rows (rbpSlots)

@[expose] public section

/-- A walk's start: the regions' sizes `ss`, the read-only ones `ro`, the registers `kn`, labels `lb`, bounds `bd`, aliases `al`, words of memory `ws` (region, offset, size, value), vector registers `vr`. -/
def wS (ss ro : List Nat) (kn : List (Reg64 × Sym)) (lb : List (Label × Nat)) (bd : List (Sym × Nat)) (al : List (Sym × Nat × Int)) (ws : List Write) (vr : List (RegMm × List Sym)) : SState :=
  { ws.foldr (fun w S ↦ S.withKnownBytes w.r w.off w.n w.v) (initRo ro ss kn lb bd al) with vregs := vr }

/-- A vector register with its own lanes. -/
def own (r : RegMm) : RegMm × List Sym := (r, (List.range 8).map (.vreg r))

end

public section

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {r : Nat} {m : MachineData}

/-- An environment whose regions past the frame are off it and apart from one another, whichever of them are written, is well formed. -/
theorem LSt.wfP {dc : DispCtx} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)} {m1 : MachineData} (h : LSt dc r X dr m1 σ m) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    (hrs : ∀ e ∈ rs, Reg1 dc m e) (hap : rs.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) : (LEnv m dc rs ro ret).WFRo := by
  have hfN : NoWrap dc.base 74480 := h.fr.frame_nw
  have hget : ∀ {i : Nat} {b : BitVec 64} {n : Nat}, (LEnv m dc rs ro ret).regions[i]? = some (b, n) → (i = 0 ∧ b = dc.base ∧ n = 74480) ∨ ∃ i', i = i' + 1 ∧ rs[i']? = some (b, n) := by
    intro i b n hi
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (dc.base, 74480) = _ from hi))
      exact .inl ⟨rfl, rfl, rfl⟩
    | succ i' => exact .inr ⟨i', rfl, hi⟩
  refine ⟨fun i b n hi ↦ ?_, fun i b n hi ↦ ?_, fun i i' b b' n n' _ hne hi hi' ↦ ?_⟩
  · rcases hget hi with ⟨-, rfl, rfl⟩ | ⟨i', -, hi⟩
    · exact hfN
    · exact (hrs _ (List.mem_of_getElem? hi)).2.2.1
  · rcases hget hi with ⟨-, rfl, rfl⟩ | ⟨i', -, hi⟩
    · exact fun j hj ↦ (h.stk _ (h.fr.frame_stack hj)).1
    · exact (hrs _ (List.mem_of_getElem? hi)).2.1
  · rcases hget hi with ⟨rfl, rfl, rfl⟩ | ⟨j, rfl, hi⟩ <;> rcases hget hi' with ⟨rfl, rfl, rfl⟩ | ⟨j', rfl, hi'⟩
    · exact absurd rfl hne
    · obtain ⟨hpos, -, hN, hoff⟩ := hrs _ (List.mem_of_getElem? hi')
      exact apart_of_off hN hfN hpos (by decide) hoff
    · obtain ⟨hpos, -, hN, hoff⟩ := hrs _ (List.mem_of_getElem? hi)
      exact (apart_of_off hN hfN hpos (by decide) hoff).symm
    · obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp (show rs[j]? = some (b, n) from hi)
      obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp (show rs[j']? = some (b', n') from hi')
      have hp := List.pairwise_iff_getElem.mp hap
      rcases Nat.lt_trichotomy j j' with hjj | rfl | hjj
      · have := hp j j' l1 l2 hjj
        rwa [e1, e2] at this
      · exact absurd rfl hne
      · have := hp j' j l2 l1 hjj
        rw [e1, e2] at this
        exact this.symm

/-- **A constant of the file** along the run: its bytes, its alignment, and a stretch keeps them. -/
theorem LRun.tableAt (he : LEntry c) (h : LRun c lines bl sp pf pv σ m) {l : Label} {bs : List UInt8} (hl : (l, bs) ∈ proveImageAll.tables) :
    BytesAt m.dmem (addrOf l) bs ∧ (addrOf l).toNat % ProverAsm.Statement.tableAlign l = 0 ∧ ∀ q, InRange (addrOf l) bs.length q → Keep c σ m.dmem q := by
  obtain ⟨hf, ho⟩ := he.image
  have hr : (addrOf l, bs.length) ∈ proveImageAll.fixed := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hl, rfl⟩)))
  have key : ∀ q, InRange (addrOf l) bs.length q → m.dmem.get? q = c.m0.dmem.get? q ∧ Keep c σ m.dmem q := fun q hq ↦ by
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := ho q ⟨_, hr, hq⟩
    have hW : ¬Wr c q := by
      rintro (h' | h' | h' | h' | h')
      · exact o3 (scratch_ret h')
      · exact o4 (out_rs (.inl h'))
      · exact o4 (out_rs (.inr h'))
      · exact o5 h'
      · exact o7 h'
    have hG : ¬(oldLine c q ∨ InRegions (c.h.proof.block 1) q) := by
      rintro (h' | h')
      · exact o7 (.inr (.inr h'))
      · exact o6 (block_blocks h')
    have e := h.frame.get_eq o2 hW hG o1
    refine ⟨e, by rw [e]; exact o1, fun hown ↦ ?_, fun hs ↦ o3 (he.stk_ret hs)⟩
    rcases h.frame.2.2.2.2.1 q hown with h' | h' | h'
    · exact o2 h'
    · exact not_isNone_of_isSome o1 h'
    · exact hG h'
  obtain ⟨t1, t2⟩ := hf.table _ hl
  exact ⟨fun i hi ↦ (key _ (inRange_at hi)).1.trans (t1 i hi), t2, fun q hq ↦ (key q hq).2⟩

/-- The walk's start describes the machine. -/
theorem wS_match {dc : DispCtx} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {ss ro : List Nat} {kn : List (Reg64 × Sym)} {lb : List (Label × Nat)} {bd : List (Sym × Nat)}
    {al : List (Sym × Nat × Int)} {ws : List Write} {vr : List (RegMm × List Sym)}
    (hs : RegionsOk ss rs)
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (LEnv m dc rs ro ret)) kn)
    (hlb : AllOf (fun p ↦ (LEnv m dc rs ro ret).base p.2 = (Kraken.Labels.label! p.1).toBitVec) lb)
    (hbd : AllOf (fun p ↦ (p.1.eval (LEnv m dc rs ro ret)).toNat < p.2) bd)
    (hal : AllOf (fun p ↦ p.1.eval (LEnv m dc rs ro ret) = (LEnv m dc rs ro ret).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hw : AllOf (fun w : Write ↦ ∀ i < w.n, m.dmem.get? ((LEnv m dc rs ro ret).base w.r + BitVec.ofNat 64 (w.off + i)) = some (NativeRustcX64.Sym.byteOf (w.v.eval (LEnv m dc rs ro ret)) i)) ws)
    (hv : AllOf (fun p ↦ VecOk (LEnv m dc rs ro ret) p.2 (m.zmms.get512 p.1)) vr) :
    Match (LEnv m dc rs ro ret) (wS (74480 :: ss) ro kn lb bd al ws vr) m := by
  have h0 : Match (LEnv m dc rs ro ret) (initRo ro (74480 :: ss) kn lb bd al) m :=
    match_ofMachine_ro (m := m) (regions := (dc.base, 74480) :: rs) ⟨rfl, hs⟩ hk hlb hbd hal
  have h1 : Match (LEnv m dc rs ro ret) (ws.foldr (fun w S ↦ S.withKnownBytes w.r w.off w.n w.v) (initRo ro (74480 :: ss) kn lb bd al)) m := by
    clear hk hlb hbd hal hv
    induction ws with
    | nil => exact h0
    | cons w ws ih => exact (ih hw.2).withKnownBytes hw.1
  refine { h1 with vregs := ?_ }
  intro r ls h
  clear h1 h0 hw
  change vlookup r vr = some ls at h
  induction vr with
  | nil => cases h
  | cons p vr ih =>
    obtain ⟨r', ls'⟩ := p
    unfold vlookup at h
    split at h
    · rename_i e; cases h; cases e; exact hv.1
    · exact ih hv.2 h

theorem vecOk_own {dc : DispCtx} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {ro : List Nat} (x : RegMm) : VecOk (LEnv m dc rs ro ret) (own x).2 (m.zmms.get512 (own x).1) := by
  intro j hj
  have hj : 64 * j < 512 := hj
  have : j < 8 := by omega
  interval_cases j <;> rfl

end

end

#guard_axioms LSt.wfP
#guard_axioms LRun.tableAt
#guard_axioms wS_match
#guard_axioms vecOk_own

end ProverX64V3Clmul.KeccakGkr.ProveLayer
