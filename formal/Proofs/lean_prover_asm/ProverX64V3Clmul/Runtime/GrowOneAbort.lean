module

public import ProverAsm.Runtime.X64.GrowOne
public import ProverX64V3Clmul.Runtime.AllocAbort
import all ProverAsm.Runtime.X64.GrowOne
import ProverAsm.Heavy

/-!
# `RawVec<T>::grow_one` below its capacity (x86-64)

`GrowOneAbortFor`: `GrowOneSpecFor` for a list whose new layout is valid (`GrowFits`): no capacity overflows, so its only stop is a failed allocation
(`AllocAbort`). `post_abort`: `GrowOne.post_step` with that stop: `finish_grow`'s error has the layout's alignment, not `0`, in RDI.
`grow_one_abort`: the contract, from a copy's two walks.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Runtime.X64.Reserve (OutR)
open ProverAsm.Statement.RawVec (GrowOnePreFor GrowOnePostFor)
open ProverAsm.Statement.TranscriptTier (VecHdr)

@[expose] public section

/-- **The layout that `grow_one` asks for is valid**: twice the capacity, at least 4 elements, in `2 ^ 63` bytes with the alignment. -/
def GrowFits (size : Nat) (h : VecHdr) : Prop := size * max (2 * h.cap.toNat) 4 + 8 ≤ 2 ^ 63

/-- **The contract of `grow_one`'s copy `sym`** for a list that `GrowFits`: it returns, or the process ends at a failed allocation. -/
def GrowOneAbortFor [Host] (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrAbort (Kraken.label! sym) (fun m ↦ GrowOnePreFor size rt S σ h m ∧ GrowFits size h) (GrowOnePostFor size align rt S σ h)

end

public section

/-- A list of at most `2 ^ 51` elements of at most `2 ^ 10` bytes fits. -/
theorem GrowFits.of_lt {size : Nat} {h : VecHdr} (hs : size ≤ 2 ^ 10) (hc : h.cap.toNat ≤ 2 ^ 51) : GrowFits size h := by
  unfold GrowFits
  have h1 : max (2 * h.cap.toNat) 4 ≤ 2 ^ 52 := by omega
  have := Nat.mul_le_mul hs h1
  omega

/-- **A list in a live block fits**: the system hands out no block of `2 ^ 61` bytes (`LiveMapped`), and twice as much is still below `2 ^ 63`. -/
theorem GrowFits.of_live [Kraken.Labels] {σ : RtState} {d : DataMem} {size : Nat} {h : VecHdr} (hL : LiveMapped σ d) (hb : ∀ b ∈ h.block size, b ∈ σ.live)
    (hs : size ≤ 2 ^ 10) : GrowFits size h := by
  by_cases hc : h.cap = 0
  · exact .of_lt hs (by rw [hc]; decide)
  · have h1 := (hL _ (hb (h.ptr, size * h.cap.toNat) (by rw [VecHdr.block, ite_eq_right hc]; exact List.mem_singleton_self _))).2.2.2.1
    unfold GrowFits
    rcases Nat.le_total (2 * h.cap.toNat) 4 with h2 | h2
    · rw [Nat.max_eq_right h2]
      omega
    · rw [Nat.max_eq_left h2, Nat.mul_left_comm]
      change size * h.cap.toNat < _ at h1
      omega

variable [Host] {k : Nat} {code : List Directive} {jt : List (Nat × Nat)} {rt : Runtime} {σ0 : RtState} {S Sf n size align : Nat} {h : VecHdr}
  {m0 : MachineData}

/-- **The error of `finish_grow` has an alignment in RDI**, not `0`, for a list that `GrowFits`. -/
theorem post_rdi {F : BitVec 64 → Prop} {rel : Option (BitVec 64 → Prop)} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 F NoH (post n) (PostG rt σ0 S size h m0) g st rel)
    (hm : Match ((post n).envAt k g st.data) ((postLeaves n)[0]'(by simp [postLeaves])).S st'.data)
    (hc : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval ((post n).envAt k g st.data) = true) (hfit : GrowFits size h) :
    reg st'.data .rdi ≠ 0 := by
  obtain ⟨-, hn, htag⟩ := hA.p
  rw [show reg st'.data .rdi = g 22 from hm.regs .rdi _ rfl]
  rcases htag with ⟨-, he⟩ | ⟨h0, -⟩
  · exact he.1 (by rw [hn]; exact hfit)
  · exfalso
    have hv : ((post n).envAt k g st.data).vars 21 = 0#64 := h0
    simp only [SBool.eval, Sym.eval, hv] at hc
    revert hc
    decide

/-- **After `finish_grow`** for a list that `GrowFits`: a failed allocation ends the process; else the function returns. -/
theorem post_abort (hp : NativeRustcX64.Placed code k)
    (hP : run code jt [] (post n).i (post n).S = some (postLeaves n))
    (hpre : GrowOnePreFor size rt S σ0 h m0) (hfit : GrowFits size h) (hS48 : 48 ≤ S) (hsz : 2 ≤ size) (hdvd : align ∣ 8)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutR σ0 S size h m0) NoH (post n) (PostG rt σ0 S size h m0) g st (rtRel (Reserve.RlsR σ0 size h))) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ GrowOnePostFor size align rt S σ0 h m0 st'.data) ∨ AllocAbort st') st := by
  refine At2.walk hp hA (cuts := []) (jt := jt) hP ⟨rfl, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' h' ↦ ?_, trivial⟩
  · exact .done _ (.inr (.of_raw hpc.1 (post_rdi hA hm hc.1 hfit)))
  · exact .done _ (.inl (post_ret hpre hS48 hsz hdvd hA h'))

/-- **A copy that passes the alignment in R8 and the size in R9 meets `GrowOneAbortFor`**, given the contract of the
`finish_grow` it calls, for an alignment that divides `8`. -/
theorem grow_one_abort {fgL sym : Label} (hp : NativeRustcX64.Placed code k) (hsym : code[0]? = some (.label sym))
    (hE : run code jt [] (GrowOne.entry n).i (GrowOne.entry n).S = some [callLeaf fgL align (some size) n])
    (hP : run code jt [] (GrowOne.post n).i (GrowOne.post n).S = some (postLeaves n))
    (hfg : FgSpec fgL rt Sf size) (hS : Sf + 48 ≤ S) (hsz : 2 ≤ size) (hsz64 : size < 2 ^ 64)
    (hdvd : align ∣ 8) (h0 : 0 < align) : GrowOneAbortFor sym size align rt S := by
  have ha8 : align ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  intro σ0 h m0 ⟨hpre, hfit⟩
  rw [show Kraken.label! sym = Host.addrOf k from hp.label (j := 0) hsym]
  have hbr : ∀ σ m, FgCore rt Sf size σ h m → reg m .r8 = BitVec.ofNat 64 align →
      (∀ b, some size = some b → reg m .r9 = BitVec.ofNat 64 b) → FgPre rt Sf size σ m ∧ (reg m .r8).toNat = align := by
    intro σ m hc h8 h9
    have hr8 : (reg m .r8).toNat = align := by rw [h8, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hr9 : (reg m .r9).toNat = size := by rw [h9 size rfl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsz64
    exact ⟨⟨hc.1, hc.2.1, ⟨by omega, by omega⟩, hr9, hc.2.2.2⟩, hr8⟩
  exact Eventually.bind (GrowOne.entry_step (Pre := fun σ m ↦ FgPre rt Sf size σ m ∧ (reg m .r8).toNat = align)
    hp hE (fun σ m ⟨hm, hr⟩ ↦ (hfg σ m hm).mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hr ▸ h3⟩) ⟨h0, ha8⟩ hbr hS hsz hpre)
    fun st ⟨g, hA⟩ ↦ post_abort hp hP hpre hfit (by omega) hsz hdvd hA

end

#guard_axioms grow_one_abort

end ProverX64V3Clmul.Runtime
