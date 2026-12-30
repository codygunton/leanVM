module

public import ProverX64V3Clmul.Execute.ExecOnce.Steps6
public import ProverX64V3Clmul.Execute.ExecOnce.HeapWin
public import ProverX64V3Clmul.Execute.ExecOnce.Steps3
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): into the parts' loop (451 to 492)

From 451 the parts' iterator is set (their buffer ghost 48, `T` of them, ghost 49):

- `p451_step`: no part, to the parts' drop (893) with everything empty; else to 470, the first part's window
  (region 12, a block of the function's);
- `p470_step`: the first part, to the loop's head (492). `Option::None`'s niche in the names' capacity (`-1`)
  is dead: a part's capacity is below `2^63` (`PartAt`), which the memory fact `M` must give (`hcap`);
- `p451_lp79`: the two.

`PInit`: the loop's first state: `hint_streams` empty with capacity `K` (ghosts 66, 69, 70), `streams`, `pops` and
`stream_of` empty (56 to 65), `printing` false (67).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- **The parts' loop's first state**: nothing pushed yet. -/
structure PInit [Kraken.Labels] (c : Call) (g0 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop)
    (K : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PAft c g0 (hsBlk K (g 70) ++ bl) M g d where
  hsBuf : K = 0 → g 70 = 4#64
  hsNew : K ≠ 0 → (g 70, 4 * K) ∉ bl
  hsCap : g 69 = BitVec.ofNat 64 K
  hsLen : g 66 = 0#64
  strs : g 56 = 0#64 ∧ g 57 = 8#64 ∧ g 58 = 0#64
  pops : g 59 = 0#64 ∧ g 60 = 8#64 ∧ g 61 = 0#64
  tab : g 62 = addrOf anon14 ∧ g 63 = 0#64 ∧ g 64 = 0#64 ∧ g 65 = 0#64
  prnt : g 67 = 0#64

/-- **At the drop's head with no part** (893): the iterator (ghost 80) at the parts' buffer. -/
def PNone [Kraken.Labels] (c : Call) (g0 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop) (K T : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PInit c g0 bl M K g d ∧ T = 0 ∧ g 80 = g0 48

/-- **At 470**: a first part. -/
def PFst [Kraken.Labels] (c : Call) (g0 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop) (K T : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PHs c g0 bl M K g d ∧ T ≠ 0

/-- **At the loop's head on the first part** (492): the part (ghost 55), the next (68), the names' capacity
(71). -/
structure PLp0 [Kraken.Labels] (c : Call) (g0 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop)
    (K T : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends PInit c g0 bl M K g d where
  nz : T ≠ 0
  part : g 55 = g0 48
  next : g 68 = g0 48 + 56#64
  cap : WordAt d.dmem (g0 48) 8 (g 71).toNat

end

public section

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop} {K T : Nat}
  {g0 g : Nat → BitVec 64} {st : MachineState}

/-- **451's step**: no part, to the drop (893); else to the first part (470). -/
theorem p451_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (h49 : g0 49 = BitVec.ofNat 64 T)
    (hT : T < 2 ^ 64) (hX : T ≠ 0 → (g0 48, 56 * T) ∈ bl) (hM : HeldM c bl M)
    (hA : AtD k c D p451 (PHs c g0 bl M K) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtD k c D c893 (PNone c g0 bl M K T) g' st') ∨
      ∃ g', AtD k c D p470 (PFst c g0 bl M K T) g' st') st := by
  have hP : PHs c g0 bl M K g st.data := hA.p
  have hrs : p451.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  have hM' : HeldM c (hsBlk K (g 53) ++ bl) M := hM.mono fun _ h ↦ List.mem_append_right _ h
  obtain ⟨hk1, hk0⟩ := ok_p451
  have hv : (p451.envAt k g st.data).vars 49 = BitVec.ofNat 64 T := (hP.ghosts 49 (by decide)).trans h49
  have hz := nzE (E := p451.envAt k g st.data) (x := .var 49) hv hT
  refine At2.walk hp hA wk451 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no part
    have h0 : T = 0 := of_decide_eq_true (hz.symm.trans hc.1)
    have hpc' : st'.pc = Host.addrOf (k + c893.i) := hpc
    have hg : ∀ j < 53, gOf (σ0 ++ [(80, .var 48)]) (p451.envAt k g st.data) j = g j := fun j hj ↦
      gOf_below (n := 53) (by decide) hj
    exact .done _ (.inl ⟨_, At2.next hA hm hpc' hk0 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (frameAl_carry (A := p451) (B := c893) (g := g) (d := st.data)
        (mA := []) (mB := []) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (frame_covD (A := p451) (B := c893) (mA := [(52, 32), (156, 16)]) (mB := [(52, 32), (156, 16)])
        rfl rfl rfl rfl (by rfl))
      ⟨{ toPAft := hP.toPAft.leaf he hrs hA hM' hm (edgeOk2_within hk0) hg
         hsBuf := hP.buf
         hsNew := hP.new
         hsCap := hP.cap
         hsLen := rfl
         strs := ⟨rfl, rfl, rfl⟩
         pops := ⟨rfl, rfl, rfl⟩
         tab := ⟨rfl, rfl, rfl, rfl⟩
         prnt := rfl }, h0, hP.ghosts 48 (by decide)⟩⟩)
  · -- a first part
    have h0 : T ≠ 0 := of_decide_eq_false (hz.symm.trans hc.1)
    have hpc' : st'.pc = Host.addrOf (k + p470.i) := hpc
    have hg : ∀ j < 53, gOf [] (p451.envAt k g st.data) j = g j := fun j hj ↦
      gOf_below (n := 53) (fun q hq ↦ by cases hq) hj
    have hL : PAft c g0 (hsBlk K (g 53) ++ bl) M (gOf [] (p451.envAt k g st.data)) st'.data :=
      hP.toPAft.leaf he hrs hA hM' hm (edgeOk2_within hk1) hg
    obtain ⟨σ', hrt⟩ := hL.rt
    obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt (List.mem_append_right _ (hX h0)) (o := 0) (n := 56)
      (show 0 + 56 ≤ 56 * T by omega) (by decide)
    have h48 : gOf [] (p451.envAt k g st.data) 48 = g0 48 + BitVec.ofNat 64 0 :=
      (hP.ghosts 48 (by decide)).trans (BitVec.add_zero _).symm
    have w1' : NoWrap (gOf [] (p451.envAt k g st.data) 48) 56 := by
      rw [h48]
      exact w1
    have w2' : Mapped st'.data.dmem (gOf [] (p451.envAt k g st.data) 48) 56 := by
      rw [h48]
      exact w2
    have w3' : ∀ i < 56, c.fr.Heapish (gOf [] (p451.envAt k g st.data) 48 + BitVec.ofNat 64 i) := by
      rw [h48]
      exact w3
    refine .done _ (.inr ⟨_, At2.next hA hm hpc' hk1
      (fresh_blk he hl (A := p451) (B := p470) (more := []) rfl rfl hA (w := 48) (n := 56) rfl rfl
        (rs2_gOf (by decide)) (by decide) w1' w2' w3')
      (fun q hq ↦ ?_)
      (frameAl_carry (A := p451) (B := p470) (g := g) (d := st.data)
        (mA := []) (mB := [(48, 56)]) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (frame_covD (A := p451) (B := p470) (mA := [(52, 32), (156, 16)])
        (mB := [(52, 32), (156, 16), (48, 56)]) rfl rfl rfl rfl (by rfl))
      ⟨{ toPAft := hL, buf := hP.buf, new := hP.new, cap := hP.cap }, h0⟩⟩)
    obtain rfl : q = (.var 48, 12, 0) := List.mem_singleton.mp hq
    exact (BitVec.add_zero _).symm

/-- **470's step**: the first part, to the loop's head (492); `None` dead. -/
theorem p470_step (hp : Placed code k) (he : Entry c) (hX : T ≠ 0 → (g0 48, 56 * T) ∈ bl) (hM : HeldM c bl M)
    (hcap : ∀ d, M d → T ≠ 0 → ∃ cap : Nat, WordAt d (g0 48) 8 cap ∧ cap < 2 ^ 63)
    (hA : AtD k c D p470 (PFst c g0 bl M K T) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtD k c D lp79 (PLp0 c g0 bl M K T) g' st') st := by
  obtain ⟨hP, hT0⟩ : PHs c g0 bl M K g st.data ∧ T ≠ 0 := hA.p
  have hrs : p470.rs = baseRs ++ [(52, 32), (156, 16), (48, 56)] := rfl
  have hM' : HeldM c (hsBlk K (g 53) ++ bl) M := hM.mono fun _ h ↦ List.mem_append_right _ h
  obtain ⟨hk1, -⟩ := ok_p470
  have h48 : g 48 = g0 48 := hP.ghosts 48 (by decide)
  obtain ⟨cap, hw, hlt⟩ := hcap _ hP.mem hT0
  have hld : (p470.envAt k g st.data).load 12 0 8 = BitVec.ofNat 64 cap := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf,
      Env.base_eq (show (p470.envAt k g st.data).regions[12]? = some (g 48, 56) from rfl), BitVec.add_zero, h48]
    exact congrArg _ hw.2
  have hcn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
  refine At2.walk hp hA wk470 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · -- `None`: a capacity of `2^64 - 1`
    exfalso
    have h1 : (low .W64 ((p470.envAt k g st.data).load 12 0 8) ==
      low .W64 (BitVec.ofNat 64 18446744073709551615)) = true := hc.1
    rw [low_W64, low_W64, hld, beq_iff_eq] at h1
    have h2 := congrArg BitVec.toNat h1
    rw [hcn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 18446744073709551615 < 2 ^ 64)] at h2
    rw [h2] at hlt
    exact absurd hlt (by decide)
  · have hpc' : st'.pc = Host.addrOf (k + lp79.i) := hpc
    have hW := edgeOk2_within hk1
    have hg : ∀ j < 53, gOf σ79 (p470.envAt k g st.data) j = g j := fun j hj ↦
      gOf_below (n := 53) (by decide) hj
    obtain ⟨σ', hrt⟩ := hP.rt
    have hw' : WordAt st'.data.dmem (g0 48) 8 cap := hw.of_agree fun i hi ↦
      held_leaf he hrs hA hm hW hrt (.inl ⟨_, List.mem_append_right _ (hX hT0),
        ProverX64V3Clmul.Hints.inRange_off0 (by show i < 56 * T; omega)⟩)
    refine .done _ ⟨_, At2.next hA hm hpc' hk1 (fresh2_none (by decide)) (fun q hq ↦ ?_)
      (frameAl_carry (A := p470) (B := lp79) (g := g) (d := st.data)
        (mA := [(48, 56)]) (mB := [(55, 56)]) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (frame_covD (A := p470) (B := lp79) (mA := [(52, 32), (156, 16), (48, 56)])
        (mB := [(52, 32), (156, 16), (55, 56)]) rfl rfl rfl rfl (by rfl))
      { toPAft := hP.toPAft.leaf he hrs hA hM' hm hW hg
        hsBuf := hP.buf
        hsNew := hP.new
        hsCap := hP.cap
        hsLen := rfl
        strs := ⟨rfl, rfl, rfl⟩
        pops := ⟨rfl, rfl, rfl⟩
        tab := ⟨rfl, rfl, rfl, rfl⟩
        prnt := rfl
        nz := hT0
        part := h48
        next := ?_
        cap := ?_ }⟩
    · obtain rfl : q = (.var 55, 12, 0) := List.mem_singleton.mp hq
      exact (BitVec.add_zero _).symm
    · show (addc (.var 48) 56).eval (p470.envAt k g st.data) = g0 48 + 56#64
      simp only [addc, Sym.eval, BinOp.apply, low_W64, ext_W64]
      exact congrArg (· + 56#64) h48
    · show WordAt st'.data.dmem (g0 48) 8 ((p470.envAt k g st.data).load 12 0 8).toNat
      rw [hld, hcn]
      exact hw'

/-- **Into the loop**, from 451: the drop with no part, or the loop's head on the first. -/
theorem p451_lp79 (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (h49 : g0 49 = BitVec.ofNat 64 T)
    (hT : T < 2 ^ 64) (hX : T ≠ 0 → (g0 48, 56 * T) ∈ bl) (hM : HeldM c bl M)
    (hcap : ∀ d, M d → T ≠ 0 → ∃ cap : Nat, WordAt d (g0 48) 8 cap ∧ cap < 2 ^ 63)
    (hA : AtD k c D p451 (PHs c g0 bl M K) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtD k c D c893 (PNone c g0 bl M K T) g' st') ∨
      ∃ g', AtD k c D lp79 (PLp0 c g0 bl M K T) g' st') st :=
  (p451_step hp he hl h49 hT hX hM hA).bind fun _ h ↦ h.elim (fun h1 ↦ .done _ (.inl h1))
    fun ⟨_, h1⟩ ↦ (p470_step hp he hX hM hcap h1).mono fun _ h2 ↦ .inr h2

#guard_axioms p451_lp79

end

end ProverX64V3Clmul.Execute.ExecOnce
