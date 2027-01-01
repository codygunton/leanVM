module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Read
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Goes
import ProverAsm.Heavy

/-!
# Walks with written blocks, and calls that may be refused (x86-64)

- `Fx`: a read-only region that the file or the loader gives: a runtime function's GOT slot, the reduction's table, another constant;
- `sS`, `sE`: a walk's start and its environment: the frame, such regions, the written ones, the read ones;
- `Base.walkS`: a walk from a state of the run to one of some places (`To`), with the run;
- `Eff`: the frame off some ranges and some blocks have the same bytes before and after a stretch;
- `Base.calloc`, `Base.malloc`: the allocations; the answer `0` is kept as the cause of a stop.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt not_unm_of_isSome scratchBlocks claimBlocks)
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (jumpTargets)
open Round
open Rows (Goes)
open ProverX64V3Clmul.KeccakGkr.RowsSums (limbN)
open ProverX64V3Clmul.Trace (eval_load wordAt_of_bytesAt)
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverAsm.Contract.Prove.Cut (Saved)
open Row (lf LayerArgs)

@[expose] public section

/-- **A read-only region** that the file or the loader gives. -/
inductive Fx where
  | got (f : Label)
  | red
  | tbl (l : Label) (n : Nat)
  deriving DecidableEq

namespace Fx

def size : Fx → Nat
  | got _ => 8
  | red => 16
  | tbl _ n => n

def reg [Kraken.Labels] : Fx → Region
  | got f => (gotAddr f, 8)
  | red => (addrOf redLbl, 16)
  | tbl l n => (addrOf l, n)

def lb (r : Nat) : Fx → List (Label × Nat)
  | got _ => []
  | red => [(redLbl, r)]
  | tbl l _ => [(l, r)]

def al (r : Nat) : Fx → List (Sym × Nat × Int)
  | got f => [(.label (f ++ "@GOTPCREL"), r, 0)]
  | _ => []

def ws (r : Nat) : Fx → List Write
  | got f => [⟨r, 0, 8, .label f⟩]
  | red => [⟨r, 0, 8, .lit gSpillLo⟩, ⟨r, 8, 8, .lit gSpillHi⟩]
  | tbl _ _ => []

def bd (r : Nat) : Fx → List (Sym × Nat)
  | red => [alignFact r 16]
  | _ => []

/-- The region is one that the file or the loader gives. -/
def okB : Fx → Bool
  | got f => decide (f ∈ runtimeSyms)
  | red => true
  | tbl l n => decide (0 < n) && proveImageAll.tables.any fun t ↦ decide (t.1 = l) && decide (t.2.length = n)

end Fx

/-- One list for each region, in the order of their numbers from `r`. -/
def fxL {α : Type} (g : Nat → Fx → List α) : Nat → List Fx → List α
  | _, [] => []
  | r, x :: xs => g r x ++ fxL g (r + 1) xs

/-- The read-only regions: the first `a`, and the last `c`, after `b` that are written. -/
def roL (a b c : Nat) : List Nat := (List.range a).map (· + 1) ++ (List.range c).map (· + (a + b + 1))

/-- **A walk's start**: the frame, the regions `fx`, the written ones of `w` bytes, the read ones of `r` bytes. -/
def sS (fx : List Fx) (w r : List Nat) (kn : List (Reg64 × Sym)) (al : List (Sym × Nat × Int)) (vr : List RegMm) (vs : List (RegMm × List Sym)) (wds : List Write) (bd : List (Sym × Nat)) : SState :=
  wS (74480 :: (fx.map Fx.size ++ (w ++ r))) (roL fx.length w.length r.length) (fr16 :: kn) (fxL Fx.lb 1 fx) (alignFact 0 16 :: alignFactAt 0 16 32 :: (fxL Fx.bd 1 fx ++ bd)) (fxL Fx.al 1 fx ++ al)
    (fxL Fx.ws 1 fx ++ wds) (vr.map own ++ vs)

/-- Its environment. -/
def sE [Kraken.Labels] (m : MachineData) (c : LCall) (fx : List Fx) (w r : List Region) (ret : BitVec 64) : Env :=
  LEnv m c.dc (fx.map Fx.reg ++ (w ++ r)) (roL fx.length w.length r.length) ret

/-- The place is one of the function's own, its written regions are the `w` after the first `f`, and a call returns to `j`. -/
def toOk (f w j : Nat) (T : To) : Bool := T.hp.all (fun x ↦ decide (f < x.1) && decide (x.1 ≤ f + w)) && okStop T.stop && retOk j T.stop

/-- **The frame's bytes off `W` and the blocks' of `K` are the same.** -/
def Eff [Kraken.Labels] (c : LCall) (K : List Region) (W : List (Nat × Nat)) (d d' : DataMem) : Prop :=
  Same (fun q ↦ (∃ j < 74480, OffR W j ∧ q = c.l + BitVec.ofNat 64 j) ∨ BlB K q) d d'

/-- The bytes of `b` are among those that a stretch of the run keeps. -/
def KeptB [Kraken.Labels] (c : LCall) (bl : List Region) (b : Region) : Prop := b ∈ bl ∨ b ∈ c.rs

/-- The ranges `W` are in the ranges `W'`, and the callees' return slot is. -/
def subW (W W' : List (Nat × Nat)) : Bool := W.all fun ab ↦ W'.any fun cd ↦ decide (cd.1 ≤ ab.1) && decide (ab.2 ≤ cd.2)

end

public section

/-! ## Lists -/

theorem allOf_append {α : Type} {P : α → Prop} : ∀ {l l' : List α}, AllOf P l → AllOf P l' → AllOf P (l ++ l')
  | [], _, _, h => h
  | _ :: _, _, h, h' => ⟨h.1, allOf_append h.2 h'⟩

theorem allOf_fxL {α : Type} {P : α → Prop} {g : Nat → Fx → List α} : ∀ {fx : List Fx} {r : Nat}, (∀ i x, fx[i]? = some x → AllOf P (g (r + i) x)) → AllOf P (fxL g r fx)
  | [], _, _ => trivial
  | x :: xs, r, h => allOf_append (h 0 x rfl) (allOf_fxL fun i y hy ↦ by rw [show r + 1 + i = r + (i + 1) by omega]; exact h (i + 1) y hy)

theorem regionsOk_fx [Kraken.Labels] : ∀ {fx : List Fx} {ss : List Nat} {es : List Region}, RegionsOk ss es → RegionsOk (fx.map Fx.size ++ ss) (fx.map Fx.reg ++ es)
  | [], _, _, h => h
  | .got _ :: _, _, _, h => ⟨rfl, regionsOk_fx h⟩
  | .red :: _, _, _, h => ⟨rfl, regionsOk_fx h⟩
  | .tbl _ _ :: _, _, _, h => ⟨rfl, regionsOk_fx h⟩

/-! ## The regions of the file and the loader -/

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData} {r : Nat}

/-- A constant of the file is off the objects and the blocks that the run writes. -/
theorem table_ours (he : LEntry c) (h : LRun c lines bl sp pf pv σ m) {l : Label} {bs : List UInt8} (hl : (l, bs) ∈ proveImageAll.tables) {q : BitVec 64} (hq : InRange (addrOf l) bs.length q) : ¬Ours c bl q := by
  obtain ⟨-, ho⟩ := he.image
  have hr : (addrOf l, bs.length) ∈ proveImageAll.fixed := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hl, rfl⟩)))
  obtain ⟨o1, o2, -, o4, -, o6, o7⟩ := ho q ⟨_, hr, hq⟩
  rintro (h' | ⟨b, hb, h'⟩)
  · exact o4 (out_rs h')
  · rcases (h.blocks b hb).2.2 q h' with h' | h' | h' | h'
    · exact o2 h'
    · exact not_unm_of_isSome o1 h'
    · exact o7 (.inr (.inr h'))
    · exact o6 (block_blocks h')

/-- **Such a region in a walk**: it is off the frame and off what the run writes. -/
theorem fx_reg (he : LEntry c) (h : LRun c lines bl sp pf pv σ m) (hr : rspOf m = c.l + BitVec.ofNat 64 r) (hdf : m.df = false) {x : Fx} (hx : x.okB = true) :
    Reg1 c.dc m x.reg ∧ ∀ q, InRange x.reg.1 x.reg.2 q → ¬Ours c bl q := by
  cases x with
  | got f =>
    have hf : f ∈ runtimeSyms := of_decide_eq_true hx
    refine ⟨((h.lst he hr hdf).regGot hf).1, fun q hq ho ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    obtain ⟨-, g2, -, g4⟩ := h.got_off he hf hi
    exact ho.elim (fun h' ↦ g2 (out_rs h')) fun ⟨b, hb, h'⟩ ↦ g4 b (h.blocks b hb).1 h'
  | red =>
    obtain ⟨-, ha, hk⟩ := h.tableAt he red_mem
    have ha : (addrOf redLbl).toNat % 16 = 0 := by
      have := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero red_align) (Nat.dvd_of_mod_eq_zero ha)
      exact Nat.mod_eq_zero_of_dvd this
    have hN : NoWrap (addrOf redLbl) 16 := by
      have := (addrOf redLbl).isLt
      unfold NoWrap
      omega
    exact ⟨(h.lst he hr hdf).regX (by decide) hN hk, fun q hq ↦ table_ours he h red_mem hq⟩
  | tbl l n =>
    simp only [Fx.okB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hx
    obtain ⟨hn, ⟨l', bs⟩, hm, rfl, rfl⟩ := hx
    obtain ⟨-, -, hk⟩ := h.tableAt he hm
    have hN := he.link.noWrap _ (List.mem_append_left _ (show (addrOf l', bs.length) ∈ proveImageAll.fixed from
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, rfl⟩)))))
    exact ⟨(h.lst he hr hdf).regX hn hN hk, fun q hq ↦ table_ours he h hm hq⟩

end

/-! ## The environment -/

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData} {fx : List Fx} {w r : List Region}
  {ret : BitVec 64}

theorem sE_fx {i : Nat} {x : Fx} (h : fx[i]? = some x) : (sE m c fx w r ret).regions[1 + i]? = some x.reg := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  show ((c.l, 74480) :: (fx.map Fx.reg ++ (w ++ r)))[1 + i]? = _
  rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left (by rw [List.length_map]; exact hi), List.getElem?_map, h]
  rfl

theorem sE_w {i : Nat} {b : Region} (h : w[i]? = some b) : (sE m c fx w r ret).regions[fx.length + 1 + i]? = some b := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  show ((c.l, 74480) :: (fx.map Fx.reg ++ (w ++ r)))[fx.length + 1 + i]? = _
  rw [show fx.length + 1 + i = fx.length + i + 1 by omega, List.getElem?_cons_succ, List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, h]

/-- A written region past the frame is one of `w`. -/
theorem sE_heap {T : To} {j : Nat} (hT : toOk fx.length w.length j T = true) {q : BitVec 64} (hq : T.Heap (sE m c fx w r ret) q) : BlB w q := by
  obtain ⟨x, hx, b, n, hb, hin⟩ := hq
  simp only [toOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hT
  obtain ⟨h1, h2⟩ := hT.1.1 x hx
  have hi : x.1 - (fx.length + 1) < w.length := by omega
  have e := sE_w (m := m) (c := c) (fx := fx) (r := r) (ret := ret) (List.getElem?_eq_getElem hi)
  rw [show fx.length + 1 + (x.1 - (fx.length + 1)) = x.1 by omega, hb] at e
  exact ⟨_, List.getElem_mem hi, by rw [← Option.some.inj e]; exact hin⟩

/-- **The environment is well formed**: the written regions are apart from one another and from the read ones, and are the run's. -/
theorem sE_wf (he : LEntry c) (h : Base c lines bl sp pf pv σ 16 m) (hfx : fx.all Fx.okB = true) (hw : ∀ b ∈ w, Reg1 c.dc m b ∧ ∀ q, InRange b.1 b.2 q → Ours c bl q) (hr : ∀ b ∈ r, Reg1 c.dc m b)
    (hww : w.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) (hwr : ∀ a ∈ w, ∀ b ∈ r, Apart a.1 a.2 b.1 b.2) : (sE m c fx w r ret).WFRo := by
  have L := h.run.lst he h.rsp h.df
  have hfx' := fun x hx ↦ fx_reg he h.run h.rsp h.df (List.all_eq_true.mp hfx x hx)
  have hfN : NoWrap c.dc.base 74480 := L.fr.frame_nw
  have hall : ∀ e ∈ fx.map Fx.reg ++ (w ++ r), Reg1 c.dc m e := fun e h' ↦ by
    rcases List.mem_append.mp h' with h' | h'
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h'
      exact (hfx' x hx).1
    · exact (List.mem_append.mp h').elim (fun h' ↦ (hw e h').1) (hr e)
  have hget : ∀ {i : Nat} {b : BitVec 64} {n : Nat}, (sE m c fx w r ret).regions[i]? = some (b, n) → (i = 0 ∧ b = c.dc.base ∧ n = 74480) ∨ ∃ i', i = i' + 1 ∧ (fx.map Fx.reg ++ (w ++ r))[i']? = some (b, n) := by
    intro i b n hi
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (c.dc.base, 74480) = _ from hi))
      exact .inl ⟨rfl, rfl, rfl⟩
    | succ i' => exact .inr ⟨i', rfl, hi⟩
  refine ⟨fun i b n hi ↦ ?_, fun i b n hi ↦ ?_, fun i i' b b' n n' hro hne hi hi' ↦ ?_⟩
  · rcases hget hi with ⟨-, rfl, rfl⟩ | ⟨i', -, hi⟩
    · exact hfN
    · exact (hall _ (List.mem_of_getElem? hi)).2.2.1
  · rcases hget hi with ⟨-, rfl, rfl⟩ | ⟨i', -, hi⟩
    · exact fun j hj ↦ (L.stk _ (L.fr.frame_stack hj)).1
    · exact (hall _ (List.mem_of_getElem? hi)).2.1
  · rcases hget hi with ⟨rfl, rfl, rfl⟩ | ⟨j, rfl, hj0⟩
    · rcases hget hi' with ⟨rfl, rfl, rfl⟩ | ⟨j', rfl, hj'⟩
      · exact absurd rfl hne
      · obtain ⟨hpos, -, hN, hoff⟩ := hall _ (List.mem_of_getElem? hj')
        exact apart_of_off hN hfN hpos (by decide) hoff
    · -- a region that is written
      have hj : fx.length ≤ j ∧ j < fx.length + w.length := by
        have hl : j < fx.length + (w.length + r.length) := by
          have := (List.getElem?_eq_some_iff.mp hj0).1
          simpa only [List.length_append, List.length_map] using this
        constructor
        · by_contra hc
          exact hro (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩))
        · by_contra hc
          exact hro (List.mem_append_right _ (List.mem_map.mpr ⟨j - (fx.length + w.length), List.mem_range.mpr (by omega), by omega⟩))
      have hwj : w[j - fx.length]? = some (b, n) := by
        rw [List.getElem?_append_right (by rw [List.length_map]; exact hj.1), List.length_map, List.getElem?_append_left (by omega)] at hj0
        exact hj0
      obtain ⟨⟨hpos, -, hN, hoff⟩, hO⟩ := hw _ (List.mem_of_getElem? hwj)
      rcases hget hi' with ⟨rfl, rfl, rfl⟩ | ⟨j', rfl, hj'⟩
      · exact (apart_of_off hN hfN hpos (by decide) hoff).symm
      · by_cases h1 : j' < fx.length
        · rw [List.getElem?_append_left (by rw [List.length_map]; exact h1), List.getElem?_map] at hj'
          obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp hj'
          obtain ⟨⟨hp', -, hN', -⟩, hf⟩ := hfx' x (List.mem_of_getElem? hx)
          rw [e] at hp' hN' hf
          exact (apartB (a := (b', n')) (b := (b, n)) hN' hN hp' hpos fun q hq hq' ↦ hf q hq (hO q hq')).symm
        · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map] at hj'
          by_cases h2 : j' - fx.length < w.length
          · rw [List.getElem?_append_left h2] at hj'
            obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp hwj
            obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp hj'
            have hp := List.pairwise_iff_getElem.mp hww
            rcases Nat.lt_trichotomy (j - fx.length) (j' - fx.length) with hjj | hjj | hjj
            · have := hp _ _ l1 l2 hjj
              rwa [e1, e2] at this
            · exact absurd (by omega) hne
            · have := hp _ _ l2 l1 hjj
              rw [e1, e2] at this
              exact this.symm
          · rw [List.getElem?_append_right (by omega)] at hj'
            exact hwr _ (List.mem_of_getElem? hwj) _ (List.mem_of_getElem? hj')

/-- **The walk's start describes the machine.** -/
theorem sE_match (he : LEntry c) (h : Base c lines bl sp pf pv σ 16 m) (hfx : fx.all Fx.okB = true) {sw sr : List Nat} (hs : RegionsOk (sw ++ sr) (w ++ r)) (hl : sw.length = w.length ∧ sr.length = r.length)
    {kn : List (Reg64 × Sym)} (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (sE m c fx w r ret)) kn) {al : List (Sym × Nat × Int)}
    (hal : AllOf (fun p ↦ p.1.eval (sE m c fx w r ret) = (sE m c fx w r ret).base p.2.1 + BitVec.ofInt 64 p.2.2) al) (vr : List RegMm)
    {vs : List (RegMm × List Sym)} (hv : AllOf (fun p ↦ VecOk (sE m c fx w r ret) p.2 (m.zmms.get512 p.1)) vs) {wds : List Write}
    (hwd : AllOf (fun w' : Write ↦ ∀ i < w'.n, m.dmem.get? ((sE m c fx w r ret).base w'.r + BitVec.ofNat 64 (w'.off + i)) = some (NativeRustcX64.Sym.byteOf (w'.v.eval (sE m c fx w r ret)) i)) wds)
    {bd : List (Sym × Nat)} (hb : AllOf (fun p ↦ (p.1.eval (sE m c fx w r ret)).toNat < p.2) bd) : Match (sE m c fx w r ret) (sS fx sw sr kn al vr vs wds bd) m := by
  obtain ⟨l1, l2, -, -⟩ := he.l_ok
  obtain ⟨hra, -, w1, w2⟩ := h.red he
  have hfx' := List.all_eq_true.mp hfx
  have hbs : ∀ {i : Nat} {x : Fx}, fx[i]? = some x → (sE m c fx w r ret).base (1 + i) = x.reg.1 := fun hx ↦ Env.base_eq (sE_fx hx)
  unfold sS
  rw [hl.1, hl.2]
  refine wS_match (rs := fx.map Fx.reg ++ (w ++ r)) (regionsOk_fx hs) ⟨h.rsp, hk⟩ (allOf_fxL fun i x hx ↦ ?_) ⟨?_, ?_, allOf_append (allOf_fxL fun i x hx ↦ ?_) hb⟩ (allOf_append (allOf_fxL fun i x hx ↦ ?_) hal)
    (allOf_append (allOf_fxL fun i x hx ↦ ?_) hwd) ?_
  · cases x with
    | got f => trivial
    | red => exact ⟨hbs hx, trivial⟩
    | tbl l n => exact ⟨hbs hx, trivial⟩
  · exact align_eval (o := 0) (k := 4) (b := c.l) (sz := 74480) rfl rfl (by decide) (by rw [BitVec.add_zero]; exact l1)
  · refine align_eval (o := 16) (k := 5) (b := c.l) (sz := 74480) rfl rfl (by decide) ?_
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · cases x with
    | got f => trivial
    | red => exact ⟨align_eval (o := 0) (k := 4) (b := addrOf redLbl) (sz := 16) (sE_fx hx) rfl (by decide) (by rw [BitVec.add_zero]; exact hra), trivial⟩
    | tbl l n => trivial
  · cases x with
    | got f => exact ⟨(BitVec.add_zero _).symm.trans (congrArg (· + BitVec.ofInt 64 0) (hbs hx).symm), trivial⟩
    | red => trivial
    | tbl l n => trivial
  · cases x with
    | got f =>
      refine ⟨fun i' hi ↦ ?_, trivial⟩
      have hg := ((h.run.lst he h.rsp h.df).regGot (f := f) (of_decide_eq_true (hfx' _ (List.mem_of_getElem? hx)))).2
      show m.dmem.get? ((sE m c fx w r ret).base (1 + i) + _) = _
      rw [hbs hx]
      refine Eq.trans ?_ ((WordAt.byte hg hi).trans ?_)
      · rw [Nat.zero_add]; rfl
      · rw [NativeRustcX64.Sym.byteOf, Nat.pow_mul]; rfl
    | red =>
      refine ⟨fun i' hi ↦ ?_, fun i' hi ↦ ?_, trivial⟩
      · show m.dmem.get? ((sE m c fx w r ret).base (1 + i) + _) = _
        rw [hbs hx]
        refine Eq.trans ?_ ((WordAt.byte w1 hi).trans ?_)
        · rw [Nat.zero_add]; rfl
        · rw [NativeRustcX64.Sym.byteOf, Nat.pow_mul]; rfl
      · show m.dmem.get? ((sE m c fx w r ret).base (1 + i) + _) = _
        rw [hbs hx]
        refine Eq.trans ?_ ((WordAt.byte w2 hi).trans ?_)
        · rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
        · rw [NativeRustcX64.Sym.byteOf, Nat.pow_mul]; rfl
    | tbl l n => trivial
  · induction vr with
    | nil => exact hv
    | cons x vr ih => exact ⟨vecOk_own x, ih⟩

end

/-! ## What stays -/

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl K K' : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ σ' : RtState} {m m' : MachineData} {d d1 d2 : DataMem} {W W' : List (Nat × Nat)}

theorem Eff.refl : Eff c K W d d := fun _ _ ↦ rfl

omit [Kraken.Labels] in
theorem subW_off (h : subW W W' = true) {j : Nat} (hj : OffR W' j) : OffR W j := fun ab hab hin ↦ by
  obtain ⟨cd, hcd, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp h ab hab)
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact hj cd hcd (by omega)

theorem Eff.mono (h : Eff c K W d d1) (hK : ∀ b ∈ K', b ∈ K) (hW : subW W W' = true) : Eff c K' W' d d1 := fun q hq ↦
  h q (hq.imp (fun ⟨j, hj, ho, e⟩ ↦ ⟨j, hj, subW_off hW ho, e⟩) fun ⟨b, hb, hq⟩ ↦ ⟨b, hK b hb, hq⟩)

theorem Eff.trans (h : Eff c K W d d1) (h' : Eff c K W d1 d2) : Eff c K W d d2 := fun q hq ↦ (h' q hq).trans (h q hq)

/-- The frame's ranges `R`. -/
theorem Eff.fr (h : Eff c K W d d1) {R : List (Nat × Nat)} (hR : offR R W = true) : Same (FrB c.m0 R) d d1 := by
  rintro q ⟨ab, hab, j, h1, h2, rfl⟩
  have := List.all_eq_true.1 hR ab hab
  rw [Bool.and_eq_true, decide_eq_true_eq] at this
  refine h _ (.inl ⟨j + 16, by omega, fun cd hcd hin ↦ ?_, lf_eq c j⟩)
  have := List.all_eq_true.1 this.2 cd hcd
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
  omega

theorem Eff.bls (h : Eff c K W d d1) {L : List Region} (hL : ∀ b ∈ L, b ∈ K) : Same (BlB L) d d1 := fun q ⟨b, hb, hq⟩ ↦ h q (.inr ⟨b, hL b hb, hq⟩)

theorem Eff.blk (h : Eff c K W d d1) {b : Region} (hb : b ∈ K) : Same (InRange b.1 b.2) d d1 := fun q hq ↦ h q (.inr ⟨b, hb, hq⟩)

/-- An object of the call is among what a stretch keeps. -/
theorem rs_keep (he : LEntry c) (R : LRun c lines bl sp pf pv σ m) {q : BitVec 64} (hq : InRegions c.rs q) : Keep c σ m.dmem q := by
  have hb := R.fix_off he (.inr (.inr hq))
  exact ⟨Option.isSome_iff_ne_none.mpr fun e ↦ hb (.inr (by rw [e]; rfl)), fun h ↦ hb (.inl h), fun hs ↦ (he.rsOff q hq).1 (he.stk_ret hs)⟩

theorem KeptB.keep (he : LEntry c) (R : LRun c lines bl sp pf pv σ m) {b : Region} (hb : KeptB c bl b) {q : BitVec 64} (hq : InRange b.1 b.2 q) : Keep c σ m.dmem q :=
  hb.elim (fun hb ↦ R.block_keep he hb hq) fun hb ↦ rs_keep he R ⟨b, hb, hq⟩

/-- **From the kit's state**: what it keeps, but `G` and `D`, which are off `K`. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LSt.eff {r : Nat} {X : BitVec 64 → Prop} (L : LSt c.dc r X W m σ' m') (hX : ∀ b ∈ K, ∀ q, InRange b.1 b.2 q → X q) : Eff c K W m.dmem m'.dmem := by
  rintro q (⟨j, hj, ho, rfl⟩ | ⟨b, hb, hq⟩)
  · exact L.frame j hj ho
  · exact (L.keep q (hX b hb q hq)).1

end

/-! ## The walk -/

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}

/-- **A walk of the function**: it writes its frame and the regions `w`, and reads `fx` and `r`. Every leaf is at one of `Ts`. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Base.walkS (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) {st : MachineState} (h : Base c lines bl sp pf pv σ 16 st.data) {i : Nat}
    (hpc : st.pc = Host.addrOf (k + i)) {cuts : List Nat} (j : Nat) {fx : List Fx} {w r : List Region} {sw sr : List Nat} {kn : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)} {vr : List RegMm}
    {vs : List (RegMm × List Sym)} {wds : List Write} {bd : List (Sym × Nat)} {Ts : List To}
    (hw : ∃ lv, run ProverProveLayer.code jumpTargets cuts i (sS fx sw sr kn al vr vs wds bd) = some lv ∧ lv.all (fun lf ↦ Ts.any (·.ok lf)) = true)
    (hT : (fx.all Fx.okB && Ts.all (toOk fx.length w.length j)) = true) (hl : sw.length = w.length ∧ sr.length = r.length)
    (hs : RegionsOk (sw ++ sr) (w ++ r)) (hwO : ∀ b ∈ w, Reg1 c.dc st.data b ∧ ∀ q, InRange b.1 b.2 q → Ours c bl q) (hrO : ∀ b ∈ r, Reg1 c.dc st.data b)
    (hww : w.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) (hwr : ∀ a ∈ w, ∀ b ∈ r, Apart a.1 a.2 b.1 b.2)
    (hk : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec)) kn)
    (hal : AllOf (fun p ↦ p.1.eval (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec) = (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hv : AllOf (fun p ↦ VecOk (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec) p.2 (st.data.zmms.get512 p.1)) vs)
    (hwd : AllOf (fun w' : Write ↦ ∀ i < w'.n, st.data.dmem.get? ((sE st.data c fx w r (Host.addrOf (k + j)).toBitVec).base w'.r + BitVec.ofNat 64 (w'.off + i)) =
      some (NativeRustcX64.Sym.byteOf (w'.v.eval (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec)) i)) wds)
    (hb : AllOf (fun p ↦ (p.1.eval (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec)).toNat < p.2) bd) {R : MachineState → Prop}
    (cont : ∀ T ∈ Ts, ∀ st', Went k c lines bl sp pf pv σ (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec) T st st' → Base c lines bl sp pf pv σ T.rsp st'.data →
      LSt c.dc T.rsp (KeepBut c σ st.data.dmem (fun _ ↦ False) (BlB w)) ((0, 16) :: T.fr) st.data σ st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  rw [Bool.and_eq_true] at hT
  obtain ⟨hfx, hT⟩ := hT
  have hT' := List.all_eq_true.mp hT
  have hH : ∀ T ∈ Ts, ∀ q, T.Heap (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec) q → BlB w q := fun T h _ ↦ sE_heap (hT' T h)
  have hO : ∀ T ∈ Ts, ∀ q, T.Heap (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec) q → Ours c bl q := fun T h q hq ↦ by
    obtain ⟨b, hb, hq⟩ := hH T h q hq
    exact (hwO b hb).2 q hq
  refine h.run.go hp he h.rsp h.df hpc (sE_wf he h hfx hwO hrO hww hwr) (sE_match he h hfx hs hl hk hal vr hv hwd hb) hw (fun T h ↦ ?_) hO fun T h' st' W ↦ cont T h' st' W (W.base he h (hO T h'))
    (W.lst.sub fun q hq ↦ ⟨hq.1, id, fun hh ↦ hq.2.2 (hH T h' q hh)⟩)
  have := hT' T h
  simp only [toOk, Bool.and_eq_true] at this
  obtain ⟨⟨-, h2⟩, h3⟩ := this
  cases e : T.stop with
  | «at» _ => trivial
  | call l i =>
    rw [e] at h3
    rw [show i = j from of_decide_eq_true h3]
    rfl
  | _ => rw [e] at h2; cases h2

/-- **… towards a stretch that may stop.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Base.walkG {s0 : MachineState} {M : MachineState → Prop} (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) {st : MachineState} (h : Base c lines bl sp pf pv σ 16 st.data) {i : Nat}
    (hpc : st.pc = Host.addrOf (k + i)) {cuts : List Nat} (j : Nat) {fx : List Fx} {w r : List Region} {sw sr : List Nat} {kn : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)} {vr : List RegMm}
    {vs : List (RegMm × List Sym)} {wds : List Write} {bd : List (Sym × Nat)} {Ts : List To}
    (hw : ∃ lv, run ProverProveLayer.code jumpTargets cuts i (sS fx sw sr kn al vr vs wds bd) = some lv ∧ lv.all (fun lf ↦ Ts.any (·.ok lf)) = true)
    (hT : (fx.all Fx.okB && Ts.all (toOk fx.length w.length j)) = true) (hl : sw.length = w.length ∧ sr.length = r.length)
    (hs : RegionsOk (sw ++ sr) (w ++ r)) (hwO : ∀ b ∈ w, Reg1 c.dc st.data b ∧ ∀ q, InRange b.1 b.2 q → Ours c bl q) (hrO : ∀ b ∈ r, Reg1 c.dc st.data b)
    (hww : w.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) (hwr : ∀ a ∈ w, ∀ b ∈ r, Apart a.1 a.2 b.1 b.2)
    (hk : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec)) kn)
    (hal : AllOf (fun p ↦ p.1.eval (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec) = (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hv : AllOf (fun p ↦ VecOk (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec) p.2 (st.data.zmms.get512 p.1)) vs)
    (hwd : AllOf (fun w' : Write ↦ ∀ i < w'.n, st.data.dmem.get? ((sE st.data c fx w r (Host.addrOf (k + j)).toBitVec).base w'.r + BitVec.ofNat 64 (w'.off + i)) =
      some (NativeRustcX64.Sym.byteOf (w'.v.eval (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec)) i)) wds)
    (hb : AllOf (fun p ↦ (p.1.eval (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec)).toNat < p.2) bd)
    (cont : ∀ T ∈ Ts, ∀ st', Went k c lines bl sp pf pv σ (sE st.data c fx w r (Host.addrOf (k + j)).toBitVec) T st st' → Base c lines bl sp pf pv σ T.rsp st'.data →
      LSt c.dc T.rsp (KeepBut c σ st.data.dmem (fun _ ↦ False) (BlB w)) ((0, 16) :: T.fr) st.data σ st'.data → Goes k s0 M st') : Goes k s0 M st := fun hr ↦
  h.walkS hp he hpc j hw hT hl hs hwO hrO hww hwr hk hal hv hwd hb fun T h1 st' W b L ↦ cont T h1 st' W b L (hr.trans W.reach)

/-- **A byte after a walk**: the same, if no written range has it. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Went.byte {env : Env} {T : To} {st st' : MachineState} (W : Went k c lines bl sp pf pv σ env T st st') {q : BitVec 64} (hq : Keep c σ st.data.dmem q)
    (h : ∀ x ∈ T.hp, ∀ b n, env.regions[x.1]? = some (b, n) → ∀ j < n, q = b + BitVec.ofNat 64 j → OffR x.2 j) : st'.data.dmem.get? q = st.data.dmem.get? q := by
  by_cases hh : T.Heap env q
  · obtain ⟨x, hx, b, n, hb, hin⟩ := hh
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
    exact W.heap x hx b n hb j hj (h x hx b n hb j hj rfl)
  · exact (W.lst.keep q ⟨hq, id, hh⟩).1

end

/-! ## The calls -/

section
variable [Host] {k S' : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl bl' : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {i : Nat} {st : MachineState} {s0 : MachineState} {M : MachineState → Prop}

/-- The run with its blocks in another order. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.perm {d : MachineData} (h : LRun c lines bl sp pf pv σ d) (hp : bl.Perm bl') : LRun c lines bl' sp pf pv σ d :=
  { h with blocks := fun b hb ↦ h.blocks b (hp.mem_iff.mpr hb), blApart := (hp.pairwise_iff fun h ↦ h.symm).mp h.blApart, blOff := fun b hb ↦ h.blOff b (hp.mem_iff.mpr hb) }

theorem keepBut0 {σ : RtState} {d : DataMem} {q : BitVec 64} (h : Keep c σ d q) : KeepBut c σ d (fun _ ↦ False) (fun _ ↦ False) q := ⟨h, id, id⟩

/-- **After an allocation**, the answer not `0`. -/
structure NewB (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (i n : Nat) (st st' : MachineState) : Prop where
  ne : reg st'.data .rax ≠ 0
  at_ : ∃ σ', AtL k c lines ((reg st'.data .rax, n) :: bl) sp pf pv σ' i st'
  saved : ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r
  eff : ∀ K, (∀ b ∈ K, KeptB c bl b) → Eff c K [(0, 16)] st.data.dmem st'.data.dmem

/-- **After an allocation that was refused.** -/
structure NullB (k : Nat) (s0 : MachineState) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (i : Nat) (f : Label) (st' : MachineState) : Prop where
  rax : reg st'.data .rax = 0
  at_ : ∃ σ', AtL k c lines bl sp pf pv σ' i st'
  null : NullFrom s0 f st'

theorem callocG (hca : CallocSpec c.rt S') (hSi : S' ≤ 32760) (he : LEntry c) (h : AtCall k c lines bl sp pf pv σ "calloc" i st) {n : Nat} (hn : (reg st.data .rdi).toNat * (reg st.data .rsi).toNat = n) (hpos : 0 < n)
    (null : ∀ st', NullB k s0 c lines bl sp pf pv i "calloc" st' → Goes k s0 M st')
    (ok : ∀ st', NewB k c lines bl sp pf pv i n st st' → BytesAt st'.data.dmem (reg st'.data .rax) (List.replicate n 0) → Goes k s0 M st') : Goes k s0 M st := by
  refine Goes.cpsR (P := fun st' ↦ ∃ σ', st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ LSt c.dc 16 (Keep c σ st.data.dmem) [(0, 16)] st.data σ' st'.data ∧
      ((reg st'.data .rax = 0 ∧ LRun c lines bl sp pf pv σ' st'.data) ∨
        (Got c lines bl sp pf pv σ st.data.dmem (reg st'.data .rax) n σ' st'.data ∧ BytesAt st'.data.dmem (reg st'.data .rax) (List.replicate n 0))))
    (fun R cont ↦ h.run.calloc hca hSi he h.rsp h.df h.pc hn hpos fun st' σ' a1 a2 a3 a4 ↦ cont st' ⟨σ', a1, a2, a3, a4⟩) ?_
  rintro st' ⟨σ', h1, h2, L, h4⟩ hre hr0
  have L' := L.sub (X' := KeepBut c σ st.data.dmem (fun _ ↦ False) fun _ ↦ False) fun q hq ↦ hq.1
  rcases h4 with ⟨h4, R⟩ | ⟨⟨h4, R, -⟩, hz⟩
  · exact null st' ⟨h4, ⟨σ', h.back he h1 h2 L' (fun q hq ↦ (hq.elim id id).elim) R⟩, ⟨st, ⟨hr0, h.pc, h1.symm⟩, hre, by rw [L.rsp, h.rsp, BitVec.add_assoc]; rfl, h4⟩⟩
  · exact ok st' ⟨h4, ⟨σ', h.back he h1 h2 L' (fun q hq ↦ (hq.elim id id).elim) R⟩, h2, fun K hK ↦ L.eff fun b hb q hq ↦ (hK b hb).keep he h.run hq⟩ hz

theorem mallocG (hmal : MallocSpec c.rt S') (hSi : S' ≤ 32760) (he : LEntry c) (h : AtCall k c lines bl sp pf pv σ "malloc" i st) {n : Nat} (hn : (reg st.data .rdi).toNat = n) (hpos : 0 < n)
    (null : ∀ st', NullB k s0 c lines bl sp pf pv i "malloc" st' → Goes k s0 M st')
    (ok : ∀ st', NewB k c lines bl sp pf pv i n st st' → Goes k s0 M st') : Goes k s0 M st := by
  refine Goes.cpsR (P := fun st' ↦ ∃ σ', st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ LSt c.dc 16 (Keep c σ st.data.dmem) [(0, 16)] st.data σ' st'.data ∧
      ((reg st'.data .rax = 0 ∧ LRun c lines bl sp pf pv σ' st'.data) ∨ Got c lines bl sp pf pv σ st.data.dmem (reg st'.data .rax) n σ' st'.data))
    (fun R cont ↦ h.run.malloc hmal hSi he h.rsp h.df h.pc hn hpos fun st' σ' a1 a2 a3 a4 ↦ cont st' ⟨σ', a1, a2, a3, a4⟩) ?_
  rintro st' ⟨σ', h1, h2, L, h4⟩ hre hr0
  have L' := L.sub (X' := KeepBut c σ st.data.dmem (fun _ ↦ False) fun _ ↦ False) fun q hq ↦ hq.1
  rcases h4 with ⟨h4, R⟩ | ⟨h4, R, -⟩
  · exact null st' ⟨h4, ⟨σ', h.back he h1 h2 L' (fun q hq ↦ (hq.elim id id).elim) R⟩, ⟨st, ⟨hr0, h.pc, h1.symm⟩, hre, by rw [L.rsp, h.rsp, BitVec.add_assoc]; rfl, h4⟩⟩
  · exact ok st' ⟨h4, ⟨σ', h.back he h1 h2 L' (fun q hq ↦ (hq.elim id id).elim) R⟩, h2, fun K hK ↦ L.eff fun b hb q hq ↦ (hK b hb).keep he h.run hq⟩

/-- **A call of `free`.** -/
theorem freeG (hfree : FreeSpec c.rt S') (hSi : S' ≤ 32760) (he : LEntry c) (h : AtCall k c lines bl sp pf pv σ "free" i st) {b : Region} (hdi : reg st.data .rdi = b.1) (hb : b ∈ bl) (hsub : bl'.Sublist bl) (hnb : b ∉ bl')
    (ok : ∀ st' σ', AtL k c lines bl' sp pf pv σ' i st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ K, (∀ b' ∈ K, KeptB c bl' b') → Eff c K [(0, 16)] st.data.dmem st'.data.dmem) → Goes k s0 M st') : Goes k s0 M st := by
  refine Goes.cps (P := fun st' ↦ ∃ σ', st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ LRun c lines bl' sp pf pv σ' st'.data ∧
      LSt c.dc 16 (KeepBut c σ st.data.dmem (InRange b.1 b.2) fun _ ↦ False) [(0, 16)] st.data σ' st'.data)
    (fun R cont ↦ h.run.free hfree hSi he h.rsp h.df h.pc hdi hb hsub hnb fun st' σ' a1 a2 a3 a4 ↦ cont st' ⟨σ', a1, a2, a3, a4⟩) ?_
  rintro st' ⟨σ', h1, h2, R, L⟩
  refine ok st' σ' (h.back he h1 h2 L (fun q hq ↦ hq.elim (fun hq ↦ (h.run.block_off he hb hq).1) False.elim) R) h2 fun K hK ↦ L.eff fun b' hb' q hq ↦ ⟨(KeptB.keep he h.run ((hK b' hb').imp_left fun h ↦ hsub.subset h) hq), fun hq' ↦ ?_, id⟩
  rcases hK b' hb' with h' | h'
  · have hne : b' ≠ b := fun e ↦ hnb (e ▸ h')
    have : Std.Symm fun a b : Region ↦ Apart a.1 a.2 b.1 b.2 := ⟨fun _ _ h ↦ h.symm⟩
    have hA : Apart b'.1 b'.2 b.1 b.2 := h.run.blApart.forall (hsub.subset h') hb hne
    have hN := fun x hx ↦ (h.run.frame.2.2.1.2.2 x (h.run.blocks x hx).1).2.1
    exact apart_not (hN b' (hsub.subset h')) (hN b hb) hA hq hq'
  · exact (h.run.block_off he hb hq').2.2 ⟨b', h', hq⟩

end

/-! ## The stops -/

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s0 : MachineState} {M : MachineState → Prop}

/-- The stop of a refused allocation. -/
@[expose] def toRef (j : Nat) (fr : List (Nat × Nat)) : To := { stop := .call rawVecHandleErrorLabel j, rsp := 8, regs := [(.rdi, .lit 8)], fr := fr }

/-- **From a cold block to the stop**: the function's own refused allocation. -/
theorem refuse (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) {st r : MachineState} {i ic j : Nat} {fr : List (Nat × Nat)} {cuts : List Nat} (h : AtL k c lines bl sp pf pv σ i st) {f l : Label}
    (hw : ∃ lv, run ProverProveLayer.code jumpTargets cuts i (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toRef j fr].any (·.ok lf)) = true)
    (hi : (ic, some l) ∈ callsIn Row.layerCode 0 Row.layerCode.length) (hf : ProverAsm.Contract.Prove.Cut.allocOf.lookup l = some (f, (· = 0))) (hn : NullFrom s0 f r) (hpc : r.pc = Host.addrOf (k + (ic + 1)))
    (hr : Reaches r st) : Goes k s0 M st := fun h0 ↦ by
  refine h.walkS hp he h.pc j (fx := []) (w := []) (r := []) hw (by simp [toOk, toRef, okStop, Round.retOk]) ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hT st' W _ _ ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  refine .done _ ⟨h0.trans W.reach, .inr (Rows.refused_lib hi hf hn hpc (hr.trans W.reach) (.inl ⟨W.stop.1, ?_⟩))⟩
  rw [W.regs (.rdi, .lit 8) (List.mem_singleton_self _)]
  exact (by decide : BitVec.ofNat 64 8 ≠ 0)

end

/-! ## Words -/

section
variable [Kraken.Labels] {c : LCall} {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {S : SState}

omit [Kraken.Labels] in
theorem lw_of {o n v : Nat} (h : WordAt m.dmem (lf c.m0 o) n v) : WordAt m.dmem (c.l + BitVec.ofNat 64 (o + 16)) n v := by rw [← lf_eq]; exact h

/-- A word of the frame before the walk. -/
theorem fl_eval {o v : Nat} (h : FW c.m0 m o v) : (fL o).eval (LEnv m c.dc rs ro ret) = BitVec.ofNat 64 v := eval_load (r := 0) (off := o + 16) (lw_of h)

theorem fl_eval64 {o : Nat} {v : BitVec 64} (h : FW c.m0 m o v.toNat) : (fL o).eval (LEnv m c.dc rs ro ret) = v := eval_load64 (r := 0) (off := o + 16) (lw_of h)

theorem wordIs_got {o : Nat} {p : Sym → Bool} (h : wordIs S o p = true) (ho : o + 24 ≤ 74480) (hm : Match (LEnv m c.dc rs ro ret) S m') :
    ∃ v, p v = true ∧ WordAt m'.dmem (lf c.m0 o) 8 (v.eval (LEnv m c.dc rs ro ret)).toNat := by
  unfold wordIs at h
  split at h
  · rename_i v _ _
    rw [Bool.and_eq_true] at h
    refine ⟨v, h.2, ?_⟩
    rw [lf_eq]
    exact wordAt_of_bytesAt (hm.bytesAt_write (r := 0) (b := c.l) (sz := 74480) rfl (by omega) (wroteAt_get h.1))
  · cases h

theorem splL_at {el : Nat → ProverAsm.FieldE.F192} {x lo hi : Nat} {y : E} (hy : el x = ProverAsm.Model.KeccakGkr.Callees.toF y) (h : SplitAt m.dmem (lf c.m0 lo) (lf c.m0 hi) y) : AtOk (LEnv m c.dc rs ro ret) el (splL x lo hi) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [lf8] at h2
  refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
  · rw [fl_eval64 h1, xorN_one]; exact ((limbN_at el x 0 (by decide)).trans (by rw [hy]; rfl)).symm
  · rw [fl_eval64 h2, xorN_one, limbN_at el x 1 (by decide), hy]; rfl
  · rw [fl_eval64 h3, xorN_one, limbN_at el x 2 (by decide), hy]; rfl

theorem karL_at {el : Nat → ProverAsm.FieldE.F192} {x lo mid cr : Nat} {y : E} (hy : el x = ProverAsm.Model.KeccakGkr.Callees.toF y) (h : KarAt m.dmem (lf c.m0 lo) (lf c.m0 mid) (lf c.m0 cr) y) :
    AtOk (LEnv m c.dc rs ro ret) el (karL x lo mid cr) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [lf8] at h2 h4 h6
  have e0 : limbN el (3 * x) = (ProverAsm.Model.KeccakGkr.Callees.toF y).c0 := (limbN_at el x 0 (by decide)).trans (by rw [hy]; rfl)
  have e1 : limbN el (3 * x + 1) = (ProverAsm.Model.KeccakGkr.Callees.toF y).c1 := (limbN_at el x 1 (by decide)).trans (by rw [hy]; rfl)
  have e2 : limbN el (3 * x + 2) = (ProverAsm.Model.KeccakGkr.Callees.toF y).c2 := (limbN_at el x 2 (by decide)).trans (by rw [hy]; rfl)
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))
  · rw [fl_eval64 h1, xorN_one, e0]
  · rw [fl_eval64 h2, xorN_one, e1]
  · rw [fl_eval64 h3, xorN_one, e2]
  · rw [fl_eval64 h4, xorN_two, e0, e1]
  · rw [fl_eval64 h5, xorN_two, e0, e2]
  · rw [fl_eval64 h6, xorN_two, e1, e2]

/-- **The limbs written at the walk's end are the element.** -/
theorem splIs_got {el : Nat → ProverAsm.FieldE.F192} {at_ : List (Sym × List Nat)} {its : List It} {lo hi : Nat} (h : splIs S at_ its lo hi = true) (h1 : lo + 32 ≤ 74480) (h2 : hi + 24 ≤ 74480)
    (ha : AtOk (LEnv m c.dc rs ro ret) el at_) (hm : Match (LEnv m c.dc rs ro ret) S m') {y : E} (hy : (valE el its).toE = y) : SplitAt m'.dmem (lf c.m0 lo) (lf c.m0 hi) y := by
  simp only [splIs, Bool.and_eq_true] at h
  obtain ⟨⟨w0, w1⟩, w2⟩ := h
  have hz : ProverAsm.Model.KeccakGkr.Callees.toF y = valE el its := by rw [← hy, toF_toE]
  obtain ⟨v0, p0, w0⟩ := wordIs_got w0 (by omega) hm
  obtain ⟨v1, p1, w1⟩ := wordIs_got w1 (by omega) hm
  obtain ⟨v2, p2, w2⟩ := wordIs_got w2 (by omega) hm
  rw [isLimb_sound ha (by decide) p0] at w0
  rw [isLimb_sound ha (by decide) p1] at w1
  rw [isLimb_sound ha (by decide) p2] at w2
  refine ⟨?_, ?_, ?_⟩
  · rw [hz]; exact w0
  · rw [hz, lf8]; exact w1
  · rw [hz]; exact w2

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Base.walkS
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.callocG
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.freeG
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.refuse
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.splIs_got
