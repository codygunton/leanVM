module

public import ProverAsm.Runtime.X64.Leg
public import ProverAsm.Runtime.X64.PlacedBut
public import ProverAsm.Layout.X64.Frag.Walks
import ProverX64V3Clmul.Runtime.BodyStep
import ProverAsm.Heavy
public meta import ProverAsm.Layout.X64.Frag.Walks
public meta import ProverAsm.Runtime.X64.PlacedBut

/-!
# `prove_execution` up to the build's start, where a later directive is another one (x86-64)

The run of `prove_execution` from its entry to the build's start (118), and to its return with an error, does not come to the first instruction of the build (119, after the label at 118), nor to those at 1856, 2010 and 2656. **`FrontPlaced k`**: the function is placed at `k`, but perhaps for one of these four. So what is proved of this stretch holds too at a host with data at one of them.

- `FrontPlaced.take`: the first 118 directives are placed;
- `FrontPlaced.walk0`, `FrontPlaced.walkL`: the two walks around the call of `layout_of`, from 69 and from 104;
- `FrontPlaced.stop_site`: the call of `panic_fmt` at 1266.
-/

namespace ProverAsm.Layout.X64.Frag

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- The instructions that may be others: the first one from the build's start, and at the three cuts of the build. -/
def backSites : List Nat := [119, 1856, 2010, 2656]

/-- **`prove_execution` is placed at `k`, but perhaps for one directive of `backSites`.** -/
def FrontPlaced [Host] (k : Nat) : Prop := ∃ c ∈ backSites, PlacedBut c code k

end

public section

private theorem noInds : code.all noInd = true := by heavy_decide

/-- The directives from which a path comes to `c` with no cut between. -/
private def near : Nat → List Nat
  | 119 => [104, 105, 106, 118, 119]
  | 1856 => List.range' 1829 28
  | 2010 => [2009, 2010]
  | _ => [2655, 2656]

private theorem near_ok : (backSites.all fun c ↦ fenceOk c code jt [] (near c)) = true := by heavy_decide

private theorem near119_ok : fenceOk 119 code jt cuts [118, 119] = true := by heavy_decide

private theorem far_ok : (backSites.all fun c ↦ decide (69 ∉ near c ∧ 1266 ∉ near c ∧ 118 ≤ c) && (c == 119 || decide (104 ∉ near c))) = true := by decide

section
variable [Host] {k : Nat}

theorem _root_.NativeRustcX64.Placed.front (h : Placed code k) : FrontPlaced k := ⟨119, by simp [backSites], .inl h⟩

instance : Coe (Placed code k) (FrontPlaced k) := ⟨Placed.front⟩

theorem FrontPlaced.take (h : FrontPlaced k) : Placed (code.take 118) k := by
  obtain ⟨c, hc, h⟩ := h
  have hf := List.all_eq_true.1 far_ok c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases h with h | ⟨-, d, -, h⟩
  · exact h.take 118
  · have h1 := h.take 118
    rwa [List.take_set_of_le hf.1.2.2] at h1

private theorem walks_of {c : Nat} {A : Cut2} (F : FenceAt c code jt cuts) (h : PlacedBut c code k) (hi : A.i ∉ F.B) {C : Env → Prop} : WalksAt (step1 Host.exe) C code k jt cuts A :=
  fun _ _ _ _ hw hwf hret hpc hm ↦ PlacedBut.walkFrom (F := F) h hi hw hwf hret hpc hm fun lf hlf _ h ↦ .done _ ⟨lf, hlf, h⟩

/-- **The walk from 69.** -/
theorem FrontPlaced.walk0 (h : FrontPlaced k) {C : Env → Prop} : WalksAt (step1 Host.exe) C code k jt cuts c0 := by
  obtain ⟨c, hc, h⟩ := h
  have hf := List.all_eq_true.1 far_ok c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  exact walks_of (FenceAt.all ⟨near c, List.all_eq_true.1 near_ok c hc, noInds⟩) h hf.1.1

/-- **The walk from 104**, `layout_of`'s return. -/
theorem FrontPlaced.walkL (h : FrontPlaced k) : Walks (step1 Host.exe) code k jt cuts cL := by
  obtain ⟨c, hc, h⟩ := h
  have hf := List.all_eq_true.1 far_ok c hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
  by_cases e : c = 119
  · subst e
    exact walks_of ⟨[118, 119], near119_ok, noInds⟩ h (by decide)
  · exact walks_of (FenceAt.all ⟨near c, List.all_eq_true.1 near_ok c hc, noInds⟩) h (hf.2.resolve_left e)

/-- **The stop call** (1266): from a state there whose 8 bytes below RSP are data memory, the run is at a stop. -/
theorem FrontPlaced.stop_site (h : FrontPlaced k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1266))
    (h8 : 8 ≤ (rspOf st.data).toNat) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  obtain ⟨c, hc, h⟩ := h
  have hf := List.all_eq_true.1 far_ok c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases h with h | ⟨h1, d, h2, h⟩
  · exact stop_call h wStop (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · refine stop_call h ((run_fence (F := ⟨near c, List.all_eq_true.1 near_ok c hc, noInds⟩) (fun j hj ↦ List.getElem?_set_ne (Ne.symm hj)) h1 (fun l hl ↦ ?_) hf.1.2.1 stopS).trans wStop) (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
    rw [List.getElem?_set] at hl
    split at hl
    · split at hl
      · exact h2 l (Option.some.inj hl)
      · cases hl
    · exact h1 l hl

end

end

end ProverAsm.Layout.X64.Frag

#guard_axioms ProverAsm.Layout.X64.Frag.FrontPlaced.walk0
#guard_axioms ProverAsm.Layout.X64.Frag.FrontPlaced.walkL
#guard_axioms ProverAsm.Layout.X64.Frag.FrontPlaced.stop_site
