module

public import ProverAsm.Runtime.X64.Cause.CalleeStep
import ProverAsm.Runtime.Hole
import ProverAsm.Heavy

/-!
# A library whose memory is full

The premises of `no_memory` can hold together. `Host.full E`: the program of a host beside a library that refuses each request for memory. It has an answer to each call (`full_live`), and it meets the four
contracts with a cause that is true (`full_library`). In the second host this library has no answer at all, and meets the contracts with the cause `False`: this is why `HostLib.Live` is no field of a host.
-/

namespace ProverAsm.Runtime.Cause

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open Kraken (Labels)

@[expose] public section

/-- The return of a call that changes only RAX, to `v`. -/
def backWith (v : BitVec 64) (s : MachineState) : MachineState := ⟨{ s.data with regs := (s.data.regs.set64 .rax v).set64 .rsp (rspOf s.data + 8#64) }, retOf s.data⟩

/-- What a refused request returns: 12 (`ENOMEM`) from `posix_memalign`, and 0 from the others. -/
noncomputable def refusal [Labels] (a : Int64) : BitVec 64 := open Classical in if a = Kraken.label! "posix_memalign" then 12 else 0

/-- **The host beside a library that refuses each request**. -/
@[instance_reducible] noncomputable def _root_.Host.full (K : Host) (E : Int64 → Prop) (off : ∀ k d, K.prog[k]? = some d → 0 < K.layout.size k → E ((K.layout.apply K.prog).addrOf k) → IsData d) : Host :=
  { K with
    library :=
      { entry := E
        ans := fun s t ↦ t = backWith (@refusal (@instLabelsOfHost K) s.pc) s
        off := off }
    refuses := True }

end

public section

theorem backWith_back (v : BitVec 64) (m : MachineData) (e : Int64) : (backWith v ⟨m, e⟩).pc = retOf m ∧ rspOf (backWith v ⟨m, e⟩).data = rspOf m + 8#64 :=
  ⟨rfl, Sym.get64_set64_self (m.regs.set64 .rax v) .rsp (rspOf m + 8#64)⟩

theorem backWith_rax (v : BitVec 64) (s : MachineState) : reg (backWith v s).data .rax = v :=
  (Sym.get64_set64_ne (s.data.regs.set64 .rax v) (r := .rsp) (r' := .rax) (rspOf s.data + 8#64) (by decide)).trans (Sym.get64_set64_self s.data.regs .rax v)

/-- A call that changes only RAX leaves the runtime as it was. -/
theorem backWith_post [Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData} (h : RtPre rt S σ m) (v : BitVec 64) (e : Int64) : RtPost rt S σ σ (fun _ ↦ False) m (backWith v ⟨m, e⟩).data :=
  ⟨⟨fun r hr ↦ (Sym.get64_set64_ne (m.regs.set64 .rax v) (r := .rsp) (r' := r) (rspOf m + 8#64) (by rintro rfl; exact absurd hr (by decide))).trans
    (Sym.get64_set64_ne m.regs (r := .rax) (r' := r) v (by rintro rfl; exact absurd hr (by decide))), fun _ _ h ↦ h⟩, h.2.1, h.2.2.1, fun _ _ ↦ rfl, fun _ h ↦ .inl h, h.2.2.2.2.1, rfl, rfl⟩

section
variable {K : Host} {E : Int64 → Prop} {off : ∀ k d, K.prog[k]? = some d → 0 < K.layout.size k → E ((K.layout.apply K.prog).addrOf k) → IsData d}

/-- **Each call has an answer.** -/
theorem full_live : (@Host.library (K.full E off)).Live := fun _ _ _ ↦ ⟨_, rfl⟩

/-- **The library with full memory meets the four contracts.** -/
theorem full_library {rt : Runtime} {S : Nat} (h0 : ∀ l ∈ (["malloc", "calloc", "realloc", "posix_memalign"] : List Label), E (@Kraken.Labels.label! (@instLabelsOfHost K) l))
    (ha : ∀ l ∈ (["malloc", "calloc", "realloc"] : List Label), @Kraken.Labels.label! (@instLabelsOfHost K) l ≠ @Kraken.Labels.label! (@instLabelsOfHost K) "posix_memalign") : @Library (K.full E off) rt S := by
  have h3 : ∀ l ∈ (["malloc", "calloc", "realloc"] : List Label), @refusal (@instLabelsOfHost K) (@Kraken.Labels.label! (@instLabelsOfHost K) l) = 0 := fun l hl ↦ ite_eq_right (ha l hl)
  have h4 : @refusal (@instLabelsOfHost K) (@Kraken.Labels.label! (@instLabelsOfHost K) "posix_memalign") = 12 := ite_eq_left rfl
  refine @Library.mk (K.full E off) rt S h0 ha (fun σ ↦ ?_) (fun σ ↦ ?_) (fun σ n ↦ ?_) fun σ ↦ ?_ <;> rintro m hP t rfl <;> refine ⟨(backWith_back _ m _).1, (backWith_back _ m _).2, ?_, ?_, fun _ ↦ trivial⟩
  · exact ⟨σ, backWith_post hP.1 _ _, .inl ⟨(backWith_rax _ _).trans (h3 "malloc" (by simp)), rfl⟩, fun _ _ h ↦ h⟩
  · exact hP.2.2.2
  · exact ⟨σ, ⟨backWith_post hP.1 _ _, .inl ⟨(backWith_rax _ _).trans (h3 "calloc" (by simp)), rfl⟩, fun _ _ h ↦ h⟩, fun h ↦ absurd ((backWith_rax _ _).trans (h3 "calloc" (by simp))) h⟩
  · exact hP.2.2.2
  · exact ⟨σ, .inl ⟨(backWith_rax _ _).trans (h3 "realloc" (by simp)), backWith_post hP.1 _ _, rfl⟩, fun _ _ h ↦ h⟩
  · exact hP.2.2.2.2.2.2.2
  · exact ⟨σ, .inr ⟨fun h ↦ absurd ((congrArg (BitVec.setWidth 32) ((backWith_rax _ _).trans h4)).symm.trans h) (by decide), backWith_post hP.1.1 _ _, rfl⟩, fun _ _ h ↦ h⟩
  · exact hP.2.2

end

end

end ProverAsm.Runtime.Cause

#guard_axioms ProverAsm.Runtime.Cause.full_library
