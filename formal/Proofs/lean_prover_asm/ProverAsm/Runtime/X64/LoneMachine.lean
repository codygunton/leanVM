module

public import ProverAsm.Runtime.LibcWitness.OneWorker
public import ProverAsm.Runtime.RunKept
public import ProverAsm.Runtime.X64.LoneClaim
public import ProverAsm.Runtime.X64.OnceMoves
import ProverAsm.Heavy

/-!
# One thread runs the claims of a safe job

A job that is safe on the pool's machine (`Safe`), for any invariant, any end and any number of workers, runs on a host
that has one thread: worker `0` makes its claims one after the other, and the other workers stay idle. Each move of the
machine is a run of the program: an instruction is the program's, a call of the C library is a run by its contract
(`LoneLib`), and a move of `Once::call` is a run of its pinned code (`Runtime/X64/OnceMoves.lean`).

- `LoneLib.segEnd_run`: the end of a segment.
- `claim_run`: a claim from a state of the machine to its return or a stop. `next_run`: an idle worker takes the next
  range of tasks and runs its claim.

What the machine's text does not say is proved here: a claim leaves the bytes `Hd` as they are, which the caller of the
trampoline reads after it. These are the workers' numbers, the caller's return address, the site's slots, the `Pool`,
and the caller's own frame.

**One premise is not a contract of the statement**, `OwnFixed`: the memory says which bytes the runtime owns. The
machine lets a proof name a new state of the runtime after each move, and no clause of `Conf.Good` keeps the word of an
open call of `Once::call` off the bytes that this state owns. With `OwnFixed` no call of the library changes that word.
Without it the word could become `5` (a caller waits). Then `Once::call` calls the futex wake with the stack `S` that
the claim named at the begin, and `OnceBeginIn` does not ask that `S` is enough for the library (`Runtime.budget`).

This is the run of one thread. It says nothing of two threads that run claims at the same time (`TCB-runtime.md`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Isa
open LibcWitness (Kp fixed_of_kp exists_moved not_none_of_some)

@[expose] public section

/-- **The memory says which bytes the runtime owns**: two states that match one memory own the same bytes. -/
def OwnFixed (rt : Runtime) : Prop :=
  ∀ (σ σ' : RtState) (d : DataMem), rt.Inv σ d → rt.Inv σ' d → ∀ q, σ.own q → σ'.own q

/-- **What a call of the C library from the state `σ₀` keeps**: each mapped byte that is neither in `Wr` nor the
runtime's has its value, and the runtime does not take it. -/
def LibKept (rt : Runtime) (Wr : BitVec 64 → Prop) (σ₀ : RtState) (d d' : DataMem) : Prop :=
  KeptBut Wr σ₀ d d' ∧ ∃ σ', rt.Inv σ' d' ∧ ∀ q, (d.get? q).isSome → ¬ Wr q → ¬ σ₀.own q → ¬ σ'.own q

/-- **The call `o` is open in the memory `d`**, and no caller waits: its word is `1`. -/
structure OpenAt [Host] (k : Nat) (rt : Runtime) (o : OnceRun) (d : DataMem) : Prop where
  code : OnceWalk.Opened k rt o
  word : WordAt d (reg o.m .rdi) 4 1

end

public section

section
variable [Host] {rt : Runtime} {σ₀ : RtState} {tb : BitVec 64} {Rd Wr : BitVec 64 → Prop} {st : MachineState}

theorem libKept_of {S : Nat} {σ' : RtState} {X Rel : BitVec 64 → Prop} {m m' : MachineData}
    (h : RtPostRel rt S σ₀ σ' X Rel m m') (hs : ∀ q, scratch m S q → Wr q) (hX : ∀ q, X q → Wr q) :
    LibKept rt Wr σ₀ m.dmem m'.dmem :=
  ⟨rtPostRel_kept h hs hX, σ', h.2.1, fun q hm hw ho hc ↦ by
    rcases h.2.2.2.2.1 q hc with h1 | h1 | h1
    · exact ho h1
    · exact not_none_of_some hm h1
    · exact hw (hX q h1)⟩

/-- **A library call that ends a segment**, with what it keeps. -/
theorem libIn_kept {stop : MachineState → Prop} {G : (BitVec 64 → Prop) → MachineState → Prop}
    (h : FreeIn (rt.at σ₀) Rd Wr st G ∨ ReallocIn (rt.at σ₀) Rd Wr st G ∨
      RtCallIn (rt.at σ₀) tb Rd Wr stop st (G fun _ ↦ False)) :
    FreeIn (rt.at σ₀) Rd Wr st (fun fr st' ↦ G fr st' ∧ LibKept rt Wr σ₀ st.data.dmem st'.data.dmem) ∨
      ReallocIn (rt.at σ₀) Rd Wr st (fun fr st' ↦ G fr st' ∧ LibKept rt Wr σ₀ st.data.dmem st'.data.dmem) ∨
      RtCallIn (rt.at σ₀) tb Rd Wr stop st
        (fun st' ↦ G (fun _ ↦ False) st' ∧ LibKept rt Wr σ₀ st.data.dmem st'.data.dmem) := by
  rcases h with ⟨S, σ, n, hb, h1, h2, h3, h4, h5⟩ | ⟨S, σ, n, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ |
    ⟨S, σ, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ | ⟨S, σ, h1, h2, h3, h4, hd, h5, h⟩ |
    ⟨S, σ, h1, h2, h3, h4, h5, h6, h⟩ | ⟨S, σ, h1, h2, h3, h4, h5, h6, h⟩ | ⟨S, σ, h1, h2, h3, h4, h5, h6, h⟩
  · obtain rfl : σ = σ₀ := hb.2
    refine .inl ⟨S, σ, n, hb, h1, h2, h3, h4, fun st' h' ↦ ⟨h5 st' h', ?_⟩⟩
    obtain ⟨-, -, ⟨σ', ⟨-, hr, -⟩ | ⟨hp, hr, -⟩, -⟩, -⟩ := h'
    · exact libKept_of (rt := rt) hr (fun q hq ↦ (h4 q (.inl (ret_of_scratch hq))).2) fun _ h ↦ False.elim h
    · exact libKept_of (rt := rt) hr (fun q hq ↦ (h4 q (.inl (ret_of_scratch hq))).2)
        fun q hq ↦ (h4 q (.inr ⟨hp, hq⟩)).2
  · obtain rfl : σ = σ₀ := hb.2
    refine .inr (.inl ⟨S, σ, n, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun st' h' ↦ ⟨h10 st' h', ?_⟩⟩)
    obtain ⟨-, -, ⟨σ', ⟨-, hr, -⟩ | ⟨-, hr, -⟩, -⟩, -⟩ := h'
    · exact libKept_of (rt := rt) hr (fun q hq ↦ (h9 q (.inl (ret_of_scratch hq))).2) fun _ h ↦ False.elim h
    · exact libKept_of (rt := rt) hr (fun q hq ↦ (h9 q (.inl (ret_of_scratch hq))).2) fun q hq ↦ (h9 q (.inr hq)).2
  · obtain rfl : σ = σ₀ := h1.2
    refine .inr (.inr (.inl ⟨S, σ, h1, h2, h3, h4, h5, h6, h7, h8, fun st' h' ↦ ⟨h st' h', ?_⟩⟩))
    obtain ⟨-, -, ⟨σ', hr, -⟩, -⟩ := h'
    exact libKept_of (rt := rt) hr (fun q hq ↦ h8 q (ret_of_scratch hq)) fun _ h ↦ False.elim h
  · obtain rfl : σ = σ₀ := h1.2
    refine .inr (.inr (.inr (.inl ⟨S, σ, h1, h2, h3, h4, hd, h5, fun st' h' ↦ ⟨h.1 st' h', ?_⟩, h.2⟩)))
    obtain ⟨-, -, ⟨σ', hr, -⟩, -⟩ := h'
    exact libKept_of (rt := rt) hr (fun q hq ↦ (h5 q (ret_of_scratch hq)).2) fun _ h ↦ False.elim h
  · obtain rfl : σ = σ₀ := h1.2
    refine .inr (.inr (.inr (.inr (.inl ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' h' ↦ ⟨h st' h', ?_⟩⟩))))
    obtain ⟨-, -, ⟨σ', ⟨-, q0, hr, -⟩ | ⟨-, hr, -⟩, -⟩, -⟩ := h'
    · exact libKept_of (rt := rt) hr (fun q hq ↦ (h5 q (ret_of_scratch hq)).2) h6
    · exact libKept_of (rt := rt) hr (fun q hq ↦ (h5 q (ret_of_scratch hq)).2) fun _ h ↦ False.elim h
  · obtain rfl : σ = σ₀ := h1.2
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' h' ↦ ⟨h st' h', ?_⟩⟩)))))
    obtain ⟨-, -, ⟨σ', hr, -⟩, -⟩ := h'
    exact libKept_of (rt := rt) hr (fun q hq ↦ (h6 q (ret_of_scratch hq)).2) fun _ h ↦ False.elim h
  · obtain rfl : σ = σ₀ := h1.2
    refine .inr (.inr (.inr (.inr (.inr (.inr ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' h' ↦ ⟨h st' h', ?_⟩⟩)))))
    obtain ⟨-, -, ⟨σ', ⟨hr, -⟩, -⟩, -⟩ := h'
    exact libKept_of (rt := rt) hr (fun q hq ↦ (h6 q (ret_of_scratch hq)).2) fun _ h ↦ False.elim h

/-- **The end of a segment is a run of the program**, for a claim that has no other one to wait for (`hno`). It keeps
the bytes `K`. A call of `Once::call` that is open after it has the word `1`, which the runtime does not own. -/
theorem LoneLib.segEnd_run {stop : MachineState → Prop} (L : LoneLib rt tb) {k : Nat} (hp : NativeRustcX64.Placed OnceCall.code k)
    {on : Option OnceRun} {oR oW held Sh K : BitVec 64 → Prop}
    {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop} (hi : rt.Inv σ₀ st.data.dmem)
    (hRd : ∀ q, Rd q → (st.data.dmem.get? q).isSome) (hW : ∀ q, Wr q ∨ Sh q → ¬ σ₀.own q)
    (hK : ∀ q, K q → (st.data.dmem.get? q).isSome ∧ ¬ Wr q ∧ ¬ Sh q ∧ ¬ σ₀.own q) (hno : ∀ a, ¬ held a)
    (ho : ∀ o, on = some o → OpenAt k rt o st.data.dmem ∧
      ∀ q, InRange (reg o.m .rdi) 4 q → ¬ Wr q ∧ ¬ σ₀.own q)
    (h : SegEnd Host.exe (rt.at σ₀) tb on Rd Wr oR oW held Sh stop st G) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ fr on', G fr on' st' ∧
      (∀ q, K q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∀ o, on' = some o → OpenAt k rt o st'.data.dmem ∧
        ∃ σ', rt.Inv σ' st'.data.dmem ∧ ∀ q, InRange (reg o.m .rdi) 4 q → ¬ σ'.own q) ∨ stop st') st := by
  -- The program's own writes, in bytes `Z`, with the open call as before.
  have stay : ∀ (d' : DataMem) (Z : BitVec 64 → Prop), SameOutside st.data.dmem d' Z → (∀ q, Z q → Wr q ∨ Sh q) →
      (∀ o, on = some o → ∀ q, InRange (reg o.m .rdi) 4 q → ¬ Z q) →
      (∀ q, K q → d'.get? q = st.data.dmem.get? q) ∧ ∀ o, on = some o → OpenAt k rt o d' ∧
        ∃ σ', rt.Inv σ' d' ∧ ∀ q, InRange (reg o.m .rdi) 4 q → ¬ σ'.own q := fun d' Z hs hz hz' ↦
    ⟨fun q hq ↦ hs q fun h ↦ (hz q h).elim (hK q hq).2.1 (hK q hq).2.2.1, fun o e ↦
      ⟨⟨(ho o e).1.code, (ho o e).1.word.kept fun q hq ↦ hs q (hz' o e q hq)⟩, σ₀,
        rt.inv_frame σ₀ _ _ hi fun p hp ↦ hs p fun h ↦ hW p (hz p h) hp, fun q hq ↦ ((ho o e).2 q hq).2⟩⟩
  have wr : ∀ d', SameOutside st.data.dmem d' Wr → _ := fun d' hs ↦
    stay d' Wr hs (fun _ h ↦ .inl h) fun o e q hq ↦ ((ho o e).2 q hq).1
  have lib : ∀ {G' : (BitVec 64 → Prop) → MachineState → Prop},
      (FreeIn (rt.at σ₀) Rd Wr st G' ∨ ReallocIn (rt.at σ₀) Rd Wr st G' ∨
        RtCallIn (rt.at σ₀) tb Rd Wr stop st (G' fun _ ↦ False)) → (∀ fr st', G' fr st' → G fr on st') →
      Eventually (step1 Host.exe) (fun st' ↦ (∃ fr on', G fr on' st' ∧
        (∀ q, K q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
        ∀ o, on' = some o → OpenAt k rt o st'.data.dmem ∧
          ∃ σ', rt.Inv σ' st'.data.dmem ∧ ∀ q, InRange (reg o.m .rdi) 4 q → ¬ σ'.own q) ∨ stop st') st := by
    intro G' hG himp
    refine (L.segEnd (libIn_kept hG)).mono fun st' ↦ .imp_left fun ⟨fr, h1, h2, σ', h3, h4⟩ ↦ ⟨fr, on, himp fr st' h1,
      fun q hq ↦ h2 q (hK q hq).1 (hK q hq).2.1 (hK q hq).2.2.2, fun o e ↦ ?_⟩
    obtain ⟨ha, hb⟩ := ho o e
    have hm : ∀ q, InRange (reg o.m .rdi) 4 q → (st.data.dmem.get? q).isSome := fun q hq ↦
      ha.word.1.isSome_of_inRange hq
    exact ⟨⟨ha.code, ha.word.kept fun q hq ↦ h2 q (hm q hq) (hb q hq).1 (hb q hq).2⟩, σ', h3,
      fun q hq ↦ h4 q (hm q hq) (hb q hq).1 (hb q hq).2⟩
  rcases h with h | ⟨a, -, haS, hat, ⟨hcl, h⟩ | h⟩ | h | h | h | ⟨-, hwd, -, h⟩ | ⟨o, e, hwd, -, -, h⟩ | ⟨-, h⟩ |
    ⟨-, h, -⟩
<<<<<<< ours
  · exact .done _ ⟨_, _, h, wr _ fun _ _ ↦ rfl⟩
  · exact .step _ _ (fun _ ↦ atomicAt_writes hat h) fun st' ⟨h1, h2⟩ ↦ .done _ ⟨_, _, h1, stay _ _ h2
      (fun q hq ↦ .inr (haS q hq).1) fun o e q hq hq' ↦ (hcl q hq').2.2 o e hq⟩
  · exact .step _ _ (Kraken.Effects.AllAcc.step1 (step1Acc_iff.mpr (step1In_writes h))) fun st' ⟨h1, h2⟩ ↦
      .done _ ⟨_, _, h1, wr _ h2⟩
=======
  · exact .done _ (.inl ⟨_, _, h, wr _ fun _ _ ↦ rfl⟩)
  · exact .step _ _ (atomicAt_writes hat h) fun st' ⟨h1, h2⟩ ↦ .done _ (.inl ⟨_, _, h1, stay _ _ h2
      (fun q hq ↦ .inr (haS q hq).1) fun o e q hq hq' ↦ (hcl q hq').2.2 o e hq⟩)
  · exact .step _ _ (Kraken.Effects.AllAcc.all (step1Acc_iff.mpr (step1In_writes h))) fun st' ⟨h1, h2⟩ ↦
      .done _ (.inl ⟨_, _, h1, wr _ h2⟩)
>>>>>>> theirs
  · exact lib (G' := fun fr ↦ G fr on) (.inl h) fun _ _ h ↦ h
  · exact lib (G' := fun fr ↦ G fr on) (.inr (.inl h)) fun _ _ h ↦ h
  · exact lib (G' := fun fr ↦ G fr on) (.inr (.inr h)) fun _ _ h ↦ h
  · obtain ⟨S, σ, f, h4, h5, h6, h7, h8, h⟩ := h
    obtain rfl : σ = σ₀ := h5.1
    refine (OnceWalk.begin_run (rt := rt.at σ) hp
      (post := fun o st' ↦ G (fun _ ↦ False) (some o) st' ∧ OnceCallback (rt.at σ) S σ st.data st'.data)
      ⟨S, σ, f, h4, h5, h6, h7, h8, fun m1 a b ↦ ⟨h m1 a b, a⟩⟩).mono ?_
    rintro st' ⟨o, o1, o2, o3, o4, o5, o6⟩
    have o7 := o6
    obtain ⟨-, -, -, -, -, hs, hr⟩ := o6
    refine .inl ⟨_, _, o5, fun q hq ↦ hs q ?_, fun o' e ↦ ?_⟩
    · rintro (hf | hf)
      · exact (hK q hq).2.1 (h8 q (scratch_mono' h5.2.1.1 (Nat.le_add_left _ _) hf))
      · exact (hK q hq).2.2.1 (hwd q hf).1
    · obtain rfl := Option.some.inj e
      refine ⟨⟨o1, by rw [← o3]; exact o4⟩, σ, hr.2.1, fun q hq ↦ ?_⟩
      rw [o2] at hq
      exact (h5.2.2.2.2.2.2.1 q hq).1
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, h⟩ := h
    refine (OnceWalk.end_lone hp (ho o e).1.code (post := fun st' ↦ G (fun _ ↦ False) none st' ∧
      SameOutside st.data.dmem st'.data.dmem fun p ↦
        InRange (reg o.m .rdi) 4 p ∨ scratch o.m (o.S + onceFrame) p)
      ⟨k1, k2, k3, k4, k5, k6, k7, k8, fun st' a b c d e f g i ↦ ⟨h st' a b c d e f g i, i⟩⟩
      (fun q hq ↦ hRd q (k7 q hq)) (ho o e).1.word).mono fun st' ⟨h1, h2⟩ ↦
        .inl ⟨_, _, h1, fun q hq ↦ h2 q ?_, fun _ e ↦ nomatch e⟩
    rintro (hf | hf)
    · exact (hK q hq).2.2.1 (hwd q hf).1
    · exact (hK q hq).2.1 (k8 q hf)
  · obtain ⟨S, σ, f, h4, h5, h6, h7, h8, h⟩ := h
    refine (OnceWalk.done_run (rt := rt.at σ₀) hp (post := fun st' ↦ G (fun _ ↦ False) on st' ∧
      SameOutside st.data.dmem st'.data.dmem Wr) ⟨S, σ, f, h4, h5, h6, h7, h8, fun st' h' ↦ ⟨h st' h', ?_⟩⟩).mono
        fun st' ⟨h1, h2⟩ ↦ .inl ⟨_, _, h1, wr _ h2⟩
    obtain ⟨-, -, -, -, -, hs, -⟩ := h'
    exact fun q hq ↦ hs q fun h ↦ hq (h8 q h)
  · exact (hno _ h).elim

end

end

/-! ## The machine with one thread -/

@[expose] public section

/-- **The bytes that a claim leaves as they were**: `Kp`, the `Pool`, and the bytes `F` of the caller's frame. -/
def Hd (D : Disp) (F : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  Kp D q ∨ InRange (reg D.m .rdi) poolBytes q ∨ F q

/-- The bytes that each worker has for itself, and those that a claim keeps, are data memory in `d`, and neither the
runtime's nor in a block that worker `0` holds. -/
def Rests (D : Disp) (F : BitVec 64 → Prop) (γ : Ghost) (d : DataMem) : Prop :=
  ∀ q, D.Local q ∨ Hd D F q → (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ InWords (γ.tok 0) q

/-- **The machine at `C` is at rest**: all workers are idle, and `d` is the shared memory. -/
structure Idle {X : Type} (D : Disp) (F : BitVec 64 → Prop) (Inv : X → Conf → Prop) (x : X) (C : Conf) (d : DataMem) :
    Prop where
  inv : Inv x C
  thr : ∀ w, C.thr w = none
  mem : C.mem = d
  loc : Rests D F C.gh d

/-- **The machine at `C` runs worker `0`'s claim `r`** and nothing else; the bytes `Hd` are as in `M`. -/
structure Alone [Host] (k : Nat) (D : Disp) (F : BitVec 64 → Prop) (M : DataMem) (C : Conf) (r : Running) : Prop where
  thr : C.thr 0 = some r
  oth : ∀ v, v ≠ 0 → C.thr v = none
  mem : r.st.data.dmem = C.mem
  loc : Rests D F C.gh C.mem
  keep : ∀ q, Hd D F q → C.mem.get? q = M.get? q
  opn : ∀ o, r.once = some o → OpenAt k D.rt o C.mem ∧ ∀ q, InRange (reg o.m .rdi) 4 q → ¬ C.gh.rt.own q

/-- **A claim's return**, entered at `m0`: the machine is at rest, the next task is `n`, and the bytes `Hd` are as in
`M`. -/
structure LoneBack {X : Type} (D : Disp) (F : BitVec 64 → Prop) (Inv : X → Conf → Prop) (M : DataMem) (n : Nat)
    (m0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  saved : ∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g
  df : st.data.df = false
  idle : ∃ x C, Idle D F Inv x C st.data.dmem ∧ C.next = n
  keep : ∀ q, Hd D F q → st.data.dmem.get? q = M.get? q

end

public section

section
variable [Host] {k : Nat} {D : Disp} {Post : Ghost → DataMem → Prop} {X : Type} {Inv : X → Conf → Prop}
  {fp : X → Conf → Nat → Foot} {F : BitVec 64 → Prop}

/-- **A claim of a safe job runs** to its return, or stops where the dispatch's claims may. -/
theorem claim_run (L : LoneLib D.rt (D.tbs 0)) (hown : OwnFixed D.rt)
    (hp : NativeRustcX64.Placed OnceCall.code k) (hT : 0 < D.T) (hs : Safe D Post Inv fp)
    (hF : ∀ q, F q → D.Local q ∧ ¬ D.Stk 0 q ∧ ¬ InRange (D.idAt 0) 8 q) {M : DataMem} :
    ∀ (n : Nat) (x : X) (C : Conf) (r : Running), Inv x C → Alone k D F M C r → r.left = n →
      Eventually (step1 Host.exe) (fun st ↦ LoneBack D F Inv M C.next r.m0 st ∨ D.stop st) r.st := by
  intro n
  induction n with
  | zero =>
    intro x C r hI o hn
    obtain ⟨⟨-, h1, h2, h3, h4, -⟩, hC⟩ := hs.ret x C 0 r hI o.thr hn
    have hv : D.View C.mem C.mem := fun q ↦ ⟨fun _ ↦ rfl, fun hq ↦ (o.loc q (.inl hq)).1⟩
    obtain ⟨C', hmv, hm, hgh, hnx, h0, hoth⟩ := exists_moved o.oth none C.gh C.next hv
    obtain ⟨x', hI', -⟩ := hC C' hmv
    refine .done _ (.inl ⟨h1, h2, h3, h4, ⟨x', C', ⟨hI', fun w ↦ ?_, by rw [hm, o.mem], ?_⟩, hnx⟩, fun q hq ↦ by
      rw [o.mem]; exact o.keep q hq⟩)
    · by_cases hw : w = 0
      · rw [hw]; exact h0
      · exact hoth w hw
    · rw [hgh, o.mem]; exact o.loc
  | succ n ih =>
    intro x C r hI o hn
    obtain ⟨hgo, hgt⟩ := hs.good x C hI
    obtain ⟨hmap, hfix, hopen, -⟩ := hgt 0 r o.thr
    have hKW : ∀ q, (fp x C 0).wr q → ¬ Hd D F q := by
      rintro q hq (hk | hk | hk)
      · exact (fixed_of_kp hk).elim (hfix q hq) (hmap q (.inr hq)).2.2.2.1
      · exact (hmap q (.inr hq)).2.2.2.1 (.inl (.inl hk))
      · exact ((hmap q (.inr hq)).2.2.2.2 (hF q hk).1).elim (hF q hk).2.1 (hF q hk).2.2
    have hKS : ∀ q, C.Shared D q → ¬ Hd D F q := by
      rintro q hq (hk | hk | hk)
      · exact (fixed_of_kp hk).elim hq.2.2.2.2.2 hq.2.2.2.2.1
      · exact hq.2.2.2.2.1 (.inl (.inl hk))
      · exact hq.1 (hF q hk).1
    refine (L.quiet (run_kept (hs.move x C 0 r n hI o.thr hn))).bind fun st1 ⟨h1, hso, hkp⟩ ↦ ?_
    rw [o.mem] at hso hkp hmap
    rcases h1 with h1 | h1
    · exact .done _ (.inr h1)
    refine (L.segEnd_run hp (K := Hd D F) (D.rt.inv_frame _ _ _ hgo.1.1 fun p ho ↦ hso p fun hw ↦
      (hmap p (.inr hw)).2.1 ho) (fun q hq ↦ hkp q (hmap q (.inl hq)).1)
      (fun q hq ↦ hq.elim (fun hq ↦ (hmap q (.inr hq)).2.1) fun hq ↦ hq.2.2.1)
      (fun q hq ↦ ⟨hkp q (o.loc q (.inr hq)).1, fun h ↦ hKW q h hq, fun h ↦ hKS q h hq, (o.loc q (.inr hq)).2.1⟩)
      (fun a ⟨v, r', o', hv, hr', _⟩ ↦ by rw [o.oth v hv] at hr'; cases hr') (fun c hc ↦ ?_) h1).bind fun st2 h2 ↦ ?_
    · have hw : ∀ q, InRange (reg c.m .rdi) 4 q → ¬ (fp x C 0).wr q := fun q hq ↦
        (hopen c hc 0 r o.thr q hq).2
      exact ⟨⟨(o.opn c hc).1.code, (o.opn c hc).1.word.kept fun q hq ↦ hso q (hw q hq)⟩,
        fun q hq ↦ ⟨hw q hq, (o.opn c hc).2 q hq⟩⟩
    rcases h2 with h2 | h2
    swap
    · exact .done _ (.inr h2)
    obtain ⟨fr, on, ⟨γ, hg, -, hC⟩, hk, hop⟩ := h2
    obtain ⟨g1, -, -, g4, g5, g6, -, -⟩ := hg
    rw [o.mem] at g1 g4 g5
    have hmp : ∀ q, D.Local q ∨ Hd D F q → (st2.data.dmem.get? q).isSome := fun q hq ↦
      g1 q (fun h ↦ h.elim (o.loc q hq).2.1 (o.loc q hq).2.2) (o.loc q hq).1
    obtain ⟨C', hmv, hm, hgh, hnx, h0, hoth⟩ := exists_moved (D := D) o.oth
      (some { r with left := n, st := st2, once := on }) γ C.next (d := st2.data.dmem) (d' := st2.data.dmem)
      fun q ↦ ⟨fun _ ↦ rfl, fun hq ↦ hmp q (.inl hq)⟩
    obtain ⟨x', hI', -⟩ := hC C' hmv
    have hsrc : ∀ q, D.Local q ∨ Hd D F q →
        ¬ (C.gh.rt.own q ∨ (C.mem.get? q).isNone ∨ InWords (C.gh.tok 0) q) := by
      rintro q hq (h | h | h)
      · exact (o.loc q hq).2.1 h
      · exact not_none_of_some (o.loc q hq).1 h
      · exact (o.loc q hq).2.2 h
    have hgo' := (hs.good x' C' hI').1
    rw [hgh, hm] at hgo'
    have key := ih x' C' { r with left := n, st := st2, once := on } hI' ⟨h0, hoth, hm.symm, fun q hq ↦ ?_,
      fun q hq ↦ ?_, fun c hc ↦ ?_⟩ rfl
    · rw [hnx] at key
      exact key
    · rw [hm, hgh]
      refine ⟨hmp q hq, fun h ↦ hsrc q hq (g4 q h), fun ⟨b, hb, hq'⟩ ↦ ?_⟩
      rcases g6 b hb with h | h
      · exact (o.loc q hq).2.2 ⟨b, h, hq'⟩
      · exact hsrc q hq (g5 b (hgo'.2.1 0 hT b hb) h q hq')
    · rw [hm, hk q hq, hso q fun h ↦ hKW q h hq]
      exact o.keep q hq
    · obtain ⟨h3, σ', h4, h5⟩ := hop c hc
      rw [hm, hgh]
      exact ⟨h3, fun q hq h ↦ h5 q hq (hown _ _ _ hgo'.1.1 h4 q h)⟩

/-- **The machine at rest takes the next tasks**: the claim of the tasks from `C.next` to `n` by worker `0`, entered at
`m0`, whose memory is the machine's but for the bytes that a worker has for itself. -/
theorem next_run (L : LoneLib D.rt (D.tbs 0)) (hown : OwnFixed D.rt)
    (hp : NativeRustcX64.Placed OnceCall.code k) (hT : 0 < D.T) (hs : Safe D Post Inv fp)
    (hF : ∀ q, F q → D.Local q ∧ ¬ D.Stk 0 q ∧ ¬ InRange (D.idAt 0) 8 q) {x : X} {C : Conf} {d : DataMem}
    (hC : Idle D F Inv x C d) {n : Nat} {m0 : MachineData} (hlt : C.next < n) (hle : n ≤ D.job.tasks)
    (hc : ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) ⟨C.next, n, 0⟩ m0)
    (hst : rspOf m0 = D.stk 0) (hid : D.idsOk → WordAt m0.dmem (D.idAt 0) 8 0)
    (hm : SameOutside d m0.dmem D.Local) (hk : Kept d m0.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ LoneBack D F Inv m0.dmem n m0 st ∨ D.stop st) ⟨m0, D.job.entry⟩ := by
  obtain ⟨hI, ht, rfl, hl⟩ := hC
  have hv : D.View C.mem m0.dmem := fun q ↦ ⟨fun hq ↦ hm q hq, fun hq ↦ hk q (hl q (.inl hq)).1⟩
  obtain ⟨j, hj⟩ := hs.start x C ⟨C.next, n, 0⟩ m0 hI (ht 0) ⟨hlt, hle, hT⟩ rfl hc hst hid hv
  obtain ⟨C', hmv, hm', hgh, hnx, h0, hoth⟩ := exists_moved (D := D) (fun v _ ↦ ht v)
    (some ⟨⟨C.next, n, 0⟩, m0, j, ⟨m0, D.job.entry⟩, none⟩) C.gh n hv
  obtain ⟨x', hI', -⟩ := hj C' hmv
  have key := claim_run L hown hp hT hs hF (M := m0.dmem) j x' C' _ hI' ⟨h0, hoth, hm'.symm, fun q hq ↦ by
    rw [hm', hgh]; exact ⟨hk q (hl q hq).1, (hl q hq).2⟩, fun q _ ↦ by rw [hm'], fun _ e ↦ nomatch e⟩ rfl
  rw [hnx] at key
  exact key

/-- **The machine at the entry is at rest**, with the first task next. -/
theorem idle_init (hs : Safe D Post Inv fp)
    (hloc : ∀ q, D.Local q ∨ Hd D F q → (D.mem.get? q).isSome ∧ ¬ D.σ.own q ∧ ¬ InWords (lineTok (D.lines 0)) q) :
    ∃ x C, Idle D F Inv x C D.mem ∧ C.next = D.first := by
  obtain ⟨x, hI⟩ := hs.init ⟨D.mem, ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩, D.first, fun _ ↦ none⟩
    rfl rfl rfl fun _ ↦ rfl
  exact ⟨x, _, ⟨hI, fun _ ↦ rfl, rfl, hloc⟩, rfl⟩

/-- **The end**: the machine at rest with no task left meets the job's end, if the workers' numbers are as at the entry.
-/
theorem Idle.post (hs : Safe D Post Inv fp) {x : X} {C : Conf} {d : DataMem} (hC : Idle D F Inv x C d)
    (hn : D.job.tasks ≤ C.next) (hid : ∀ q, D.Id q → d.get? q = D.mem.get? q) :
    ∃ γ, Post γ d ∧ RtAt D.rt γ.rt d ∧ Rests D F γ d := by
  obtain ⟨hI, ht, rfl, hl⟩ := hC
  exact ⟨C.gh, hs.fin x C hI ht hn C.mem (fun q ↦ ⟨fun _ ↦ rfl, fun hq ↦ (hl q (.inl hq)).1⟩) hid,
    (hs.good x C hI).1.1, hl⟩

end

end

#guard_axioms LoneLib.segEnd_run
#guard_axioms claim_run
#guard_axioms next_run
#guard_axioms Idle.post

end ProverAsm.Runtime
