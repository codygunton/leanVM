module

public import ProverAsm.Witness.X64.Lanes.Back
public import ProverAsm.Runtime.X64.CallRule

/-!
# `run`'s `lanes` closure meets its contract

`lanes_spec`: with `S'` bytes of stack for `memcpy`, the closure meets `LanesSpec` with `S' + 1328`. The prologue
(`prologue_spec`) reaches the lane loop's head for lane `0`; each lane's head
(`lane_spec`) the word loop's head for word `0`; each word's body (`word_spec`) the second
`memcpy`'s return with its run written, from where the back edge (`back_spec`) goes to the next word,
the next lane or the return. Induction on the words left (`word_loop`) and on the lanes left
(`lane_loop`).
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1 ProverAsm.Runtime

@[expose] public section

/-- The closure's postcondition at a machine state, for the call `c`. -/
def Call.Post [Host] (c : Call) (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    LanesPost c.S c.col c.st c.n c.g c.mm c.m0 st.data

end

public section

theorem ofNat_ne_of_beq {a b : Nat} (h : (!(BitVec.ofNat 64 a == BitVec.ofNat 64 b)) = true) : a ≠ b := by
  rintro rfl
  simp at h

theorem ofNat_eq_of_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (!(BitVec.ofNat 64 a == BitVec.ofNat 64 b)) = false) : a = b := by
  simp only [Bool.not_eq_false', beq_iff_eq] at h
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

section
variable [Host] {c : Call} {k : Nat} {rt : Runtime}


/-- **The back edge**: from the second `memcpy`'s return, the next word's head, the next lane's head
or the return. -/
theorem back_spec (hp : Placed code k) (h : c.Ok) {l w : Nat} {d : MachineData} (hm : c.Mid l w d)
    (ihw : w + 1 < 8 → ∀ d', c.WordInv l (w + 1) d' →
      Eventually (RunStepIn Host.exe rt.loose c.Rd c.Wr) c.Post ⟨d', Host.addrOf (k + gatherAt)⟩)
    (ihl : l + 1 < 25 → ∀ d', c.LaneInv (l + 1) d' →
      Eventually (RunStepIn Host.exe rt.loose c.Rd c.Wr) c.Post ⟨d', Host.addrOf (k + laneAt)⟩) :
    Eventually (RunStepIn Host.exe rt.loose c.Rd c.Wr) c.Post ⟨d, Host.addrOf (k + call2Ret)⟩ := by
  have c96 : (bEnv c w d).load 0 96 8 = BitVec.ofNat 64 (w + 1) := by
    have := h.bEnv_load (w := w) (o := 88) hm.f88
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have c48 : (bEnv c w d).load 0 48 8 = BitVec.ofNat 64 (l + 1) := by
    have := h.bEnv_load (w := w) (o := 40) hm.f40
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hl := hm.hl; have hw := hm.hw
  have hF := h.F_facts; have hS := h.rsp0_ge; have hSd : c.S = c.S' + 1328 := rfl; have hP := h.toNat_push; have ht :=
      h.rsp0_top
  refine walk_thenRun hp wC4 (h.bEnv_wf hm) (.of ⟨ProverAsm.Runtime.rwIn (h.stack_in (a := c.F - 8#64) (n := fSize)
      (by rw [toNat_F8 h.h8F]; omega)
      (by rw [toNat_F8 h.h8F]; simp only [fSize]; omega)),
    ProverAsm.Runtime.roIn (show 1 ∈ [1, 2] by decide) fun i hi ↦ (h.stack_in (a := c.rsp0 - 48#64) (n := 56)
        (by omega) (by omega) i hi).1,
    ProverAsm.Runtime.roIn (show 2 ∈ [1, 2] by decide) fun i hi ↦ .inr (.inr (.inr (.inl ⟨(".LCPI214_5", [255, 0], 1),
        by simp [lanesTables], inRange_ofNat hi (by decide)⟩))), trivial⟩) ⟨trivial, trivial, trivial, trivial⟩ rfl
        (h.bEnv_match hm)
    ⟨fun st hst ↦ ?_, fun st hst ↦ ?_, fun st hst ↦ ?_, trivial⟩
  · obtain ⟨hm', hc, hpc⟩ := hst
    have hc1 := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, c96] at hc1
    have hlt : w + 1 < 8 := by have := ofNat_ne_of_beq hc1; omega
    obtain ⟨d', pc⟩ := st
    simp only [Stop.Ok] at hpc
    subst hpc
    exact ihw hlt d' (h.back_word hm hm' hlt)
  · obtain ⟨hm', hc, hpc⟩ := hst
    have hc1 := hc.1
    have hc2 := hc.2.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, c96, c48] at hc1 hc2
    have hl1 : l + 1 < 25 := by have := ofNat_ne_of_beq hc1; omega
    have hw7 : w = 7 := by have := ofNat_eq_of_beq (by omega) (by decide) hc2; omega
    obtain ⟨d', pc⟩ := st
    simp only [Stop.Ok] at hpc
    subst hpc
    exact ihl hl1 d' (h.back_lane hm hm' hw7 hl1)
  · obtain ⟨hm', hc, hpc⟩ := hst
    have hc1 := hc.1
    have hc2 := hc.2.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, c96, c48] at hc1 hc2
    have hl24 : l = 24 := by have := ofNat_eq_of_beq (by omega) (by decide) hc1; omega
    have hw7 : w = 7 := by have := ofNat_eq_of_beq (by omega) (by decide) hc2; omega
    obtain ⟨hrsp, hsv, hsame, hkept, hdf, hruns, hret⟩ := h.back_ret hm hm' hw7 hl24
    refine .done _ ⟨?_, hrsp, fun l' hl' w' hw' ↦ hruns l' hl' w' hw', hsame, ⟨hsv, hkept⟩, hdf⟩
    simp only [Stop.Ok] at hpc
    rw [hpc, hret, retOf_eq_word]

/-- **The word loop**, by induction on the words left. -/
theorem word_loop (hp : Placed code k) (hcpy : rt.budget ≤ c.S') (h : c.Ok) {l : Nat}
    (ihl : l + 1 < 25 → ∀ d', c.LaneInv (l + 1) d' →
      Eventually (RunStepIn Host.exe rt.loose c.Rd c.Wr) c.Post ⟨d', Host.addrOf (k + laneAt)⟩) :
    ∀ n w d, n + w = 7 → c.WordInv l w d →
      Eventually (RunStepIn Host.exe rt.loose c.Rd c.Wr) c.Post ⟨d, Host.addrOf (k + gatherAt)⟩ := by
  intro n
  induction n with
  | zero =>
    intro w d hn hi
    refine (word_spec hp hcpy h hi).bindR fun ⟨d3, pc⟩ ⟨hpc, hm⟩ ↦ ?_
    simp only at hpc
    subst hpc
    exact back_spec hp h hm (fun hlt ↦ absurd hlt (by omega)) ihl
  | succ n ih =>
    intro w d hn hi
    refine (word_spec hp hcpy h hi).bindR fun ⟨d3, pc⟩ ⟨hpc, hm⟩ ↦ ?_
    simp only at hpc
    subst hpc
    exact back_spec hp h hm (fun _ d' hi' ↦ ih (w + 1) d' (by omega) hi') ihl

/-- **The lane loop**, by induction on the lanes left. -/
theorem lane_loop (hp : Placed code k) (hcpy : rt.budget ≤ c.S') (h : c.Ok) :
    ∀ n l d, n + l = 24 → c.LaneInv l d →
      Eventually (RunStepIn Host.exe rt.loose c.Rd c.Wr) c.Post ⟨d, Host.addrOf (k + laneAt)⟩ := by
  intro n
  induction n with
  | zero =>
    intro l d hn hl
    refine (lane_spec hp h hl).bindR fun ⟨d1, pc⟩ ⟨hpc, hi⟩ ↦ ?_
    simp only at hpc
    subst hpc
    exact word_loop hp hcpy h (fun hl1 ↦ absurd hl1 (by omega)) 7 0 d1 rfl hi
  | succ n ih =>
    intro l d hn hl
    refine (lane_spec hp h hl).bindR fun ⟨d1, pc⟩ ⟨hpc, hi⟩ ↦ ?_
    simp only at hpc
    subst hpc
    exact word_loop hp hcpy h (fun _ d' hl' ↦ ih (l + 1) d' (by omega) hl') 7 0 d1 rfl hi

end

/-- **`run`'s `lanes` closure meets its contract**, with `memcpy`'s stack below its frame. -/
theorem lanes_spec [Host] {rt : Runtime} {k S' : Nat} (hp : Placed code k) (hcpy : rt.budget ≤ S') :
    LanesSpec rt (S' + 1328) := by
  intro cp gp col st n g mm m hpre
  let c : Call := ⟨m, S', cp, gp, col, st, n, g, mm⟩
  have h : c.Ok := Call.ok_of_pre hpre
  have hentry : Kraken.label! lanesLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hentry]
  refine (prologue_spec hp h).bindR fun ⟨d, pc⟩ ⟨hpc, hl⟩ ↦ ?_
  simp only at hpc
  subst hpc
  exact (lane_loop hp hcpy h 24 0 d rfl hl).monoR fun st hst ↦ hst

end

end ProverAsm.Witness.X64.Lanes
