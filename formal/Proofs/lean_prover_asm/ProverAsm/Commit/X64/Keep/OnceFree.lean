module

public import ProverAsm.Commit.X64.Keep.JReady
public import ProverAsm.Runtime.OnceFree
import ProverAsm.Heavy

/-!
# The runtime does not take the builder's `Once` word while claims run

`Runtime/OnceFree.lean` for the bytes of `commit_keeping`'s builder, whose `Once` word is at `304`.

- `header_entry`: each of the builder's 328 bytes is shared, and not in the memory from which blocks can come, at the
  start of a dispatch in `transform`. It takes `CommitPre`, and it names what it needs of the dispatch.
- `header_onceOwn`: a safe job on that dispatch, whose open calls are on the builder's word, has `RtOff` for these bytes
  and `OnceOwn`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **The builder's bytes at a dispatch in `transform`.** `e` is the state at `transform`'s entry. `d` is a state from
which the dispatch takes its runtime's state and its lines (`hrt`). The premises on the dispatch `D`:

- `hT`, `hp`, `hw`, `hc`, `hi`: it is on this pool, with its workers' array, cells and numbers;
- `hk`: the memory at `drain`'s entry has what was mapped at the start, but for the runtime's;
- `hs`: `drain`'s stack is in `transform`'s;
- `hpm`: the site made no worker's record new in the pool's memory;
- `P`: the claims' stacks are at legal places. -/
theorem header_entry (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {e d : MachineData} (he : rspOf e = Fragment.fragBase m0) {D : Disp}
    (hrt : DispatchRt rt σ0 D.σ pool wp cell T sc [] D.lines m0 d) (hT : D.T = T) (hT2 : 2 ≤ T)
    (hp : reg D.m .rdi = pool) (hw : D.wp = wp) (hc : D.cell = cell)
    (hi : ∀ w < T, D.idAt w = sc.tbs w + addrOf workerIdDtpoffLabel)
    (hk : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem D.m.dmem)
    (hs : ∀ q, scratch D.m (D.S + drainFrame) q → scratchRet e Sr q)
    (hpm : ∀ q, PoolMem pool wp T D.m.dmem q → PoolMem pool wp T d.dmem q)
    (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64}
    (hq : InRange (frameAt m0 1344) 328 q) : ¬ D.Local q ∧ ¬ RtMem D.σ D.T D.lines D.mem q := by
  have hfr : Fragment.InFrag m0 2888 q := h.2.2.1.inFrag_slot (by decide) hq
  have hP := prot_frame h (by omega) hfr
  have hm := hP.mapped hk
  have hn := frame_not_reads h hfr
  have pm : ¬ PoolMem pool wp T D.m.dmem q := fun a ↦ hn (used_start hrt (.inl (.inl (hpm q a))))
  refine P.shared_entry hm (fun a ↦ slot_not_scratchRet h hSr he hq (hs q a)) ?_ ?_ ?_
  · rintro (a | ⟨-, w, hwT, a⟩)
    · rw [hc] at a
      exact hn (.inl (.inr (.inr (.inr (.inl a)))))
    · rw [hT] at hwT
      rw [hi w hwT] at a
      exact hn (.inr (.inl ⟨w, hwT, .inr a⟩))
  · rintro (a | ⟨i, -, hiT, h0, a⟩)
    · rw [hp] at a
      exact pm ⟨hT2, .inl (ctr_pool a)⟩
    · rw [hT] at hiT
      rw [hw] at h0 a
      exact pm ⟨hT2, .inr (.inr ⟨i, hiT, h0, a⟩)⟩
  · rw [hT]
    rintro (a | a | ⟨i, hiT, a⟩)
    · exact hP.not_own hrt a
    · rw [Option.isNone_iff_eq_none.mp a] at hm
      cases hm
    · exact hP.not_scratch hrt
        ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hiT, List.mem_cons_of_mem _ List.mem_cons_self⟩, a⟩

end

/-- The builder's `Once` word is of its 328 bytes. -/
theorem header_word {p q : BitVec 64} (hq : InRange (p + BitVec.ofNat 64 mbOnce) 4 q) : InRange p 328 q := by
  unfold mbOnce at hq
  unfold InRange at hq ⊢
  bv_omega

/-- **At most one claim runs the closure of the builder's `Once` word.** The job `D` is safe on the machine, its bytes
of the builder are as `header_entry` gives them (`hZ`), and it opens calls only on the builder's word (`hw`). -/
theorem header_onceOwn [Host] {m0 : MachineData} {D : Disp} {Post : Ghost → DataMem → Prop} {X : Type}
    {Inv : X → Conf → Prop} {fp : X → Conf → Nat → Foot} (h : Safe D Post Inv fp)
    (hZ : ∀ q, InRange (frameAt m0 1344) 328 q → ¬ D.Local q ∧ ¬ RtMem D.σ D.T D.lines D.mem q)
    (hw : ∀ x C w r o, Inv x C → C.thr w = some r → r.once = some o →
      reg o.m .rdi = frameAt m0 1344 + BitVec.ofNat 64 mbOnce) :
    Safe D Post (fun x C ↦ (Inv x C ∧ RtOff D (InRange (frameAt m0 1344) 328) C) ∧ OnceOwn D C) fp :=
  h.onceOwn_of_entry hZ fun x C w r o hx hr ho q hq ↦ header_word (by rwa [hw x C w r o hx hr ho] at hq)

end

#guard_axioms header_entry
#guard_axioms header_onceOwn

end ProverAsm.Commit.X64.Keep
