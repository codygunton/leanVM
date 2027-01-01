module

public import ProverAsm.Runtime.X64.RustAlloc
public import Elf.X64.LibStep
import all ProverAsm.Runtime.X64.RustAlloc
public import ProverAsm.Runtime.RtTail
public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Runtime.X64.FinishGrow
public meta import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.LibcWitness.Bcmp
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public import ProverAsm.Runtime.X64.CallRule
public import ProverAsm.Runtime.X64.Reach
public import ProverAsm.Runtime.X64.BuildStage
import Elf.X64.Sym.Cfg.RtPost
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# An experiment: `__rust_alloc` beside the library's own step

The contracts of `malloc` and `posix_memalign` and the contract of `__rust_alloc` with `Host.step` in place of the machine's step, and the proof of `RustAlloc.lean` with
the same replacement. The first part is what a change of the executor and of `Reach.lean` gives once for all callers.
-/

namespace ProverAsm.Runtime.LibRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement

@[expose] public section

/-- `Spec` under the host's own step. -/
abbrev Spec [Host] (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop := Host.library.Spec entry P Q

def MallocSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "malloc")
    (fun m ↦ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m)
    (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false)

def PosixMemalignSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "posix_memalign")
    (fun m ↦ PosixMemalignPre rt S σ m ∧ CallRule m)
    (fun m m' ↦ PosixMemalignPost rt S σ m m' ∧ m'.df = false)

/-- `MallocSpec` with the cause `why` of a null answer. -/
def MallocWhy [Host] (rt : Runtime) (S : Nat) (why : Prop) : Prop :=
  ∀ σ, Spec (Kraken.label! "malloc")
    (fun m ↦ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m)
    (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false ∧ (reg m' .rax = 0 → why))

/-- `PosixMemalignSpec` with the cause `why` of an error number. -/
def PosixMemalignWhy [Host] (rt : Runtime) (S : Nat) (why : Prop) : Prop :=
  ∀ σ, Spec (Kraken.label! "posix_memalign")
    (fun m ↦ PosixMemalignPre rt S σ m ∧ CallRule m)
    (fun m m' ↦ PosixMemalignPost rt S σ m m' ∧ m'.df = false ∧ ((reg m' .rax).setWidth 32 ≠ 0 → why))

def RustAllocSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! rustAllocLabel)
    (fun m ↦ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ PowTwo (reg m .rsi).toNat ∧ CallRule m)
    (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (fun p ↦ p.toNat % (reg m .rsi).toNat = 0)) ∧ m'.df = false)

inductive Reaches [Host] : MachineState → MachineState → Prop
  | refl (a : MachineState) : Reaches a a
  | step {a b c : MachineState} : (∃ Q, Host.step a Q) → (∀ Q : MachineState → Prop, Host.step a Q → Q b) → Reaches b c → Reaches a c

def CallsAt [Host] (s0 : MachineState) (l : Label) (e : Int64) (c : MachineState) : Prop :=
  Reaches s0 c ∧ c.pc = Kraken.label! l ∧ retOf c.data = e

def AnsweredVia [Host] (s0 : MachineState) (l : Label) (e : Int64) (C : BitVec 64 → Prop)
    (why : MachineState → MachineState → Prop) (st : MachineState) : Prop :=
  ∃ c r, CallsAt s0 l e c ∧ Reaches c r ∧ r.pc = e ∧ rspOf r.data = rspOf c.data + 8#64 ∧ C (reg r.data .rax) ∧
    why c r ∧ Reaches r st

def Stage.FailedIn [Host] (G : Stage) (c r : MachineState) : Prop :=
  ∃ s ∈ G.libs, AnsweredVia c s.callee s.ret s.fails s.why r

end

public section

variable [Host]

theorem _root_.Eventually.bindH {p q : MachineState → Prop} {s : MachineState} (h : Eventually Host.step p s) (k : ∀ s', p s' → Eventually Host.step q s') : Eventually Host.step q s :=
  eventually_trans _ p q s h k

theorem _root_.Eventually.monoH {p q : MachineState → Prop} {s : MachineState} (h : Eventually Host.step p s) (k : ∀ s', p s' → q s') : Eventually Host.step q s :=
  eventually_weaken _ p q s k h

/-- A step with its possible results. -/
theorem step_meet {s : MachineState} {Q : MachineState → Prop} (h : Host.step s Q) : Host.step s fun t ↦ Q t ∧ ∀ Q' : MachineState → Prop, Host.step s Q' → Q' t := by
  rcases h with ⟨he, h⟩ | ⟨he, h⟩
  · exact .inl ⟨he, fun t ht ↦ ⟨h t ht, fun Q' h' ↦ h'.elim (·.2 t ht) fun h' ↦ absurd he h'.1⟩⟩
  · refine .inr ⟨he, ?_⟩
    have := ProverX64V3Clmul.DispKit.all_meet h
    exact NativeRustcX64.Sym.step1_mono this fun t ht ↦ ⟨ht.1, fun Q' h' ↦ h'.elim (fun h' ↦ absurd h'.1 he) fun h' ↦ ht.2 Q' h'.2⟩

theorem eventually_reaches {Q : MachineState → Prop} {s : MachineState} (h : Eventually Host.step Q s) : Eventually Host.step (fun st ↦ Q st ∧ Reaches s st) s := by
  induction h with
  | done s hq => exact .done _ ⟨hq, .refl s⟩
  | step s mid hs _ ih =>
    exact .step _ _ (step_meet hs) fun st h ↦ (ih st h.1).monoH fun _ h' ↦ ⟨h'.1, .step ⟨_, hs⟩ h.2 h'.2⟩

/-- Two possible runs, one after the other. -/
theorem Reaches.trans {x y z : MachineState} (h : Reaches x y) (h' : Reaches y z) : Reaches x z := by
  induction h with
  | refl => exact h'
  | step h1 h2 _ ih => exact .step h1 h2 (ih h')

/-- A cause on the run to `st` is one on the run on to `st'`. -/
theorem AnsweredVia.trans {s0 : MachineState} {l : Label} {e : Int64} {C : BitVec 64 → Prop}
    {why : MachineState → MachineState → Prop} {st st' : MachineState} (h : AnsweredVia s0 l e C why st)
    (h' : Reaches st st') : AnsweredVia s0 l e C why st' :=
  let ⟨c, r, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨c, r, h1, h2, h3, h4, h5, h6, h7.trans h'⟩

/-- **A contract with the run to its return**: the post also has RSP 8 above, and the run from the entry to the
return. -/
theorem Spec.reaches {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : Spec e P Q) :
    Spec e P (fun m m' ↦ Q m m' ∧ rspOf m' = rspOf m + 8#64 ∧ Reaches ⟨m, e⟩ ⟨m', retOf m⟩) := fun m hm ↦
  (eventually_reaches (h m hm)).monoH fun st ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h2, by rw [← h1]; exact h4⟩

/-- **A walk from a cut whose leaves get the run from its start**: as `At2.walk`, each leaf's continuation given
that `st` reaches the leaf's state. -/
theorem At2.walkReachH {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat}
    {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)}
    (hp : NativeRustcX64.Placed code k) (hA : At2 k m0 fsz Out H A P g st rel) {lv : List Leaf}
    (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches st st' →
      Eventually (Host.step) R st') lv) :
    Eventually (Host.step) R st :=
  (eventually_reaches (Eventually.toHost (At2.walk hp hA hw hret (R := fun s ↦ ∃ lf : Leaf, lf.Holds (A.envAt k g st.data) k s ∧
      ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches st st' → Eventually (Host.step) R st')
    (allOf_imp (fun lf hc _ hh ↦ .done _ ⟨lf, hh, hc⟩) cont)))).bindH fun s ⟨⟨_, hh, hc⟩, hr⟩ ↦ hc s hh hr


section
variable {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
  {rel : Option (BitVec 64 → Prop)}

/-- `At2.call` under the host's own step. -/
theorem At2.callH (hA : At2 k m0 fsz Out H A P g st rel) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    {Qc : MachineData → MachineData → Prop}
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    (hspec : LibRun.Spec (Kraken.Labels.label! l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S lim clim cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data rel ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (Host.step) (fun st2 => At2 k m0 fsz Out H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 rel) st1 :=
  (Host.library.spec_apply hspec hpc.1 hPc).bindH fun _ h =>
    .done _ (At2.call_result hA hm hi hok (h.1.trans hpc.2) h.2.1 h.2.2 hB)


end

end

end ProverAsm.Runtime.LibRun

namespace ProverAsm.Runtime.LibRun.RustAlloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Isa.RustcRustAlloc
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of word_at)

open ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.RustAlloc ProverAsm.Runtime.LibRun

set_option Elab.async false

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sp : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **After `posix_memalign`**: the return, with its block or `0`; a `0` with `Cz`, which a code of
`posix_memalign` that is not `0` gives at the cut (and which the run on keeps). -/
theorem post_stepR (hp : NativeRustcX64.Placed code k) (hpre : RtPre rt S σ0 m0) (hS : 16 ≤ S)
    {Cz : MachineState → Prop} (hCz : ∀ s s', Cz s → Reaches s s' → Cz s')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (Out σ0 S m0) NoH post
      (fun g d ↦ PostP rt σ0 S m0 g d ∧ ((g 20).setWidth 32 ≠ 0 → Cz ⟨d, Host.addrOf (k + 19)⟩)) g st
      (rtRel σ0.own)) :
    Eventually (Host.step) (fun s ↦ Done rt S σ0 m0 s ∧ (reg s.data .rax = 0 → Cz s)) st := by
  have hreg : (post.envAt k g st.data).regions = frameRs m0 := post_regions hA
  obtain ⟨⟨hdf, hhk, σ1, ⟨hinv1, hla1, hgs1, hown1⟩, hcase⟩, hcz⟩ := hA.p
  have hcz0 : (g 20).setWidth 32 ≠ 0 → Cz st := fun h20 ↦ by
    have hpc0 : st.pc = Host.addrOf (k + 19) := hA.pc
    have h := hcz h20
    rcases st with ⟨d, p⟩
    dsimp only at hpc0
    subst hpc0
    exact h
  have hS0 := hpre.1.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  -- the return, either leaf: no write, the frame and the outer memory as `RtPost` allows
  have hret : ∀ {S' : SState} {st' : MachineState},
      Match (post.envAt k g st.data) S' st'.data →
      st'.pc = Int64.ofBitVec ((Sym.var 16).eval (post.envAt k g st.data)) →
      exitOk 16 post.toCut S' (.var 16) [] = true → S'.mem = [] →
      st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧
        RtPost rt S σ0 σ1 (fun _ ↦ False) m0 st'.data ∧ Kept st.data.dmem st'.data.dmem ∧
        HoleKept m0 st'.data := by
    intro S' st' hm hpc hok hmem
    obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
    have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
    have hk : Kept st.data.dmem st'.data.dmem := by rw [hd]; exact fun _ h => h
    have hhk' : HoleKept m0 st'.data := fun p hp hn => by rw [hd]; exact hhk p hp hn
    refine ⟨h1, h2, hm.df.trans hdf, ⟨rtPost_saved h3 fun _ h => h, by rw [hd]; exact hinv1, by rw [hd]; exact hla1,
      h4.mono fun a h => ?_, fun a ha => ?_, by rw [hd]; exact hgs1⟩, hk, hhk'⟩
    · rcases h with h | h | h | h
      · exact .inr (.inl (inLim_scratch hS0 hS hreg (L := [(0, 0, 16)]) rfl
          (by simpa [post] using h)).1)
      · exact h.elim
      · rcases h with h | h
        · exact .inl h
        · refine .inr (.inl ?_)
          unfold scratch
          rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
          omega
      · exact .inr (.inr (.inr h))
    · rcases hown1 a ha with h | h
      · exact .inl h
      · exact .inr (.inl h)
  refine At2.walkReachH hp hA (cuts := []) (jt := jumpTable code) wPost ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- the failure: RAX `0`
    intro st' ⟨hm, hc, hpc⟩ hr
    obtain ⟨h1, h2, hdf', hpost, -, hhk'⟩ := hret hm hpc (by decide +kernel) rfl
    have hz : cZ.eval (post.envAt k g st.data) = false := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_true'] at this
      exact this
    have h20 : (g 20).setWidth 32 ≠ 0 := of_decide_eq_false (cZ_spec hz).symm
    have hrax : reg st'.data .rax = 0 := hm.regs .rax (.lit 0) rfl
    rcases hcase with ⟨h0, -⟩ | ⟨-, hl⟩
    · exact absurd h0 h20
    exact .done _ ⟨⟨h1, h2, ⟨σ1, hpost, .inl ⟨hrax, hl⟩, hhk'⟩, hdf'⟩, fun _ ↦ hCz _ _ (hcz0 h20) hr⟩
  · -- the block
    intro st' ⟨hm, hc, hpc⟩ _
    obtain ⟨h1, h2, hdf', hpost, hk, hhk'⟩ := hret hm hpc (by decide +kernel) rfl
    have hz : cZ.eval (post.envAt k g st.data) = true := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_false'] at this
      exact this
    have h20 : (g 20).setWidth 32 = 0 := of_decide_eq_true (cZ_spec hz).symm
    have hrax : reg st'.data .rax = g 21 := hm.regs .rax (.var 21) rfl
    rcases hcase with ⟨-, hH, hal, hl⟩ | ⟨h0, -⟩
    · have hne : g 21 ≠ 0 := (hla1.2.2 _ (by rw [hl]; exact List.mem_cons_self ..)).2.2.1
      refine .done _ ⟨⟨h1, h2, ⟨σ1, hpost, .inr ⟨by rw [hrax]; exact hne, ?_, ?_, ?_⟩, hhk'⟩, hdf'⟩,
        fun h0 ↦ absurd (hrax.symm.trans h0) hne⟩
      · rw [hrax]
        exact ⟨fun i hi => hk _ (hH.1 i hi), hH.2.1, hH.2.2⟩
      · rw [hrax]; exact hal
      · rw [hrax]; exact hl
    · exact absurd h20 h0

/-- **After `posix_memalign`**: the return, with its block or `0`. -/
theorem post_step (hp : NativeRustcX64.Placed code k) (hpre : RtPre rt S σ0 m0) (hS : 16 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (Out σ0 S m0) NoH post (PostP rt σ0 S m0) g st (rtRel σ0.own)) :
    Eventually (Host.step) (Done rt S σ0 m0) st :=
  (post_stepR (Cz := fun _ ↦ True) hp hpre hS (fun _ _ _ _ ↦ trivial) { hA with p := ⟨hA.p, fun _ ↦ trivial⟩ }).monoH
    fun _ h ↦ h.1

/-- **The entry's walk**: the tail call of `malloc`, or the call of `posix_memalign` and the
return after it; a `0` answered because one of them failed (`rustAllocStage`), for the cause `why`. -/
theorem entry_stepR {why : Prop} (hp : NativeRustcX64.Placed code k) (hmal : MallocWhy rt S why) (hpm : PosixMemalignWhy rt Sp why)
    (hS : Sp + 16 ≤ S) (hpre : RtPre rt S σ0 m0) (hpos : 0 < (reg m0 .rdi).toNat)
    (hdf : CallRule m0) {j : Nat}
    (hj : (reg m0 .rsi).toNat = 2 ^ j) :
    Eventually (Host.step) (fun st ↦ Done rt S σ0 m0 st ∧
      (reg st.data .rax = 0 → LibRun.Stage.FailedIn (rustAllocStage k (retOf m0)) ⟨m0, Host.addrOf k⟩ st ∧ why))
      ⟨m0, Host.addrOf k⟩ := by
  have hS16 : 16 ≤ S := by omega
  have hA := entry_at (k := k) hpre hdf.df hS16
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨⟨hS0, hS1, -⟩, hinv0, -, -, hgs0, hoff⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h16 := rsp_sub (x := rspOf m0) (n := 16) (by omega)
  have hb0 : (entry.envAt k (g0 m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 16 :=
    Env.base_eq (env := entry.envAt k (g0 m0) m0) (n := 24) (by rw [hreg]; rfl)
  have hv4 : (entry.envAt k (g0 m0) m0).vars 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hv5 : (entry.envAt k (g0 m0) m0).vars 5 = reg m0 .rdi := hA.fixed.regs .rdi
  refine At2.walkReachH hp hA (cuts := []) (jt := jumpTable code) wEntry ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- the call of `posix_memalign`
    rintro st1 ⟨hm, -, hpc⟩ hr1
    have hpc' : st1.pc = Kraken.label! "posix_memalign" ∧ retOf st1.data = Host.addrOf (k + 19) := hpc
    obtain ⟨hpc1, hpc2⟩ := hpc'
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 16 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 16)]) (by decide +kernel)
    have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hinv0 fun a ha =>
      hso1 a fun h => (inLim_ent hpre hS16 hreg (L := [(0, 0, 16)]) rfl h).2 (.inl ha)
    have hgs := ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs0 hso1
      (inLim_not_got hpre hS16 hreg (L := [(0, 0, 16)]) rfl)
    have hPc := rtpre_callee hpre hS hrsp hk1 hinv hgs
    -- the arguments
    have hout : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 16 + BitVec.ofNat 64 8 := by
      show st1.data.regs.get64 .rdi = _
      rw [hm.regs .rdi (.ptr 0 8) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 8 = _
      rw [hb0]
      rfl
    have hout' : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 8 := by
      rw [hout, toNat_add_ofNat _ _ (by rw [h16]; omega), h16]
      omega
    have hrsi : (reg st1.data .rsi).toNat = if 9 ≤ 2 ^ j then 2 ^ j else 8 := by
      show (st1.data.regs.get64 .rsi).toNat = _
      rw [hm.regs .rsi alignS rfl, alignS_spec, hv4, hj]
    have hrdx : reg st1.data .rdx = reg m0 .rdi := (hm.regs .rdx (.var 5) rfl).trans hv5
    have hob : ∀ i < 8, (rspOf m0).toNat - 8 ≤ (reg st1.data .rdi + BitVec.ofNat 64 i).toNat ∧
        (reg st1.data .rdi + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat := fun i hi => by
      rw [toNat_add_ofNat _ _ (by omega), hout']
      omega
    have hPre : PosixMemalignPre rt Sp σ0 st1.data ∧ CallRule st1.data := by
      refine ⟨⟨hPc, by rw [hrsi]; exact palign.1, fun i hi => ?_, by unfold NoWrap; omega,
        fun i hi => ⟨?_, ?_⟩, fun l hl i hi hin => ?_, by rw [hrdx]; exact hpos⟩, (by call_rule hm.df.trans hdf.df)⟩
      · exact hk1 _ (stack_ok hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
          (by have := hob i hi; omega) (by have := hob i hi; omega)).1
      · exact (stack_ok hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i) (by have := hob i hi; omega)
          (by have := hob i hi; omega)).2
      · unfold scratchRet
        rw [hrsp]
        have h3 : (rspOf m0 - BitVec.ofNat 64 16 - BitVec.ofNat 64 Sp).toNat =
            (rspOf m0).toNat - 16 - Sp := by rw [rsp_sub (by omega), h16]
        rw [inRange_iff (by omega), h3]
        have := hob i hi
        omega
      · rw [inRange_nat (by unfold NoWrap; omega), hout'] at hin
        refine hoff l hl i hi ?_
        unfold scratchRet
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
        omega
    have hb0' : (entry.envAt k (g0 m0) m0).regions[0]? =
        some (rspOf m0 - BitVec.ofNat 64 16, 24) := by rw [hreg]; rfl
    have hnwo : NoWrap (reg st1.data .rdi) 8 := by unfold NoWrap; omega
    refine Eventually.bindH (At2.callH hA.toRel hm hpc (Spec.reaches (hpm σ0)) hPre rfl (B := post) (H' := NoH)
      (P' := fun g d ↦ PostP rt σ0 S m0 g d ∧ ((g 20).setWidth 32 ≠ 0 →
        AnsweredVia ⟨m0, Host.addrOf k⟩ "posix_memalign" (Host.addrOf (k + 19)) (fun v ↦ v.setWidth 32 ≠ 0)
          (fun _ _ ↦ True) ⟨d, Host.addrOf (k + 19)⟩ ∧ why))
      (σ := []) (res := [(.rax, 20)]) (resM := [(0, 8, 21)]) (p := 3)
      (lim := [(0, 0, 16)]) (clim := [(0, 8, 16)]) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sp a ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 hA2 =>
        (post_stepR (Cz := fun s ↦ AnsweredVia ⟨m0, Host.addrOf k⟩ "posix_memalign" (Host.addrOf (k + 19)) (fun v ↦ v.setWidth 32 ≠ 0) (fun _ _ ↦ True) s ∧ why) hp hpre hS16 (fun _ _ h h' ↦ ⟨h.1.trans h', h.2⟩) hA2).monoH fun _ ⟨hd, hc⟩ ↦
          ⟨hd, fun h0 ↦ ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self, (hc h0).1⟩, (hc h0).2⟩⟩
    rintro st2 ⟨⟨⟨σ', hres, hhk2⟩, hdf2, hwhy⟩, hrsp2, hR2⟩
    have hhk1 : HoleKept m0 st1.data := HoleKept.of_sameOutside hso1 fun _ h =>
      (inLim_ent hpre hS16 hreg (L := [(0, 0, 16)]) rfl h).1
    have hpost : RtPost rt Sp σ0 σ' (InRange (reg st1.data .rdi) 8) st1.data st2.data := by
      rcases hres with ⟨-, q, h, -⟩ | ⟨-, h, -⟩
      · exact h
      · exact ProverAsm.Runtime.X64.FinishGrow.rtpost_mono h fun _ h => h.elim
    have hown2 : ∀ a, σ'.own a → σ0.own a ∨ Unm m0 a := by
      intro a ha
      rcases hres with ⟨-, q, -, hng, -⟩ | ⟨-, h, -⟩
      · exact (hng a ha).imp_right (unm_of_kept hk1)
      · rcases h.2.2.2.2.1 a ha with h | h | h
        · exact .inl h
        · exact .inr (unm_of_kept hk1 h)
        · exact h.elim
    have hg21 : gC [] [(.rax, 20)] [(0, 8, 21)] (entry.envAt k (g0 m0) m0) st2.data 21 =
        word st2.data.dmem (reg st1.data .rdi) := by
      show word _ ((entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 8) = _
      rw [hb0, hout]
    have hg20 : gC [] [(.rax, 20)] [(0, 8, 21)] (entry.envAt k (g0 m0) m0) st2.data 20 =
        reg st2.data .rax := rfl
    refine ⟨⟨hpost.2.2.2.1.mono fun a ha => ?_, fun a ha => ?_, fun r b n hr i hi ha => ?_,
        hpost.keep.map_rt (f := fun R a => (σ0.own a ∨ scratch st1.data Sp a ∨ (st1.data.dmem.get? a).isNone) ∧
          (R a ∨ Unm m0 a)) fun a h => ⟨.inl h, .inl h⟩, hpost.regs⟩,
      (fun c hc => by cases hc), fresh2_none (by decide : post.rs.length ≤ 3),
      (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a hh => .inl (covered_all (ex := exOf [(.rax, 20)] [(0, 8, 21)]) (gC_gok _ _ _ _ _)
        (by decide +kernel) (hh.elim id False.elim)), ?_⟩
    · -- the callee's footprint
      rcases ha with ha | ha | ha | ha
      · exact .inr (.inl (.inl ha))
      · exact .inr (.inl (.inr (.inl ha)))
      · refine .inl ⟨(0, 8, 16), List.mem_singleton_self _, _, 24, hb0', ?_, ?_⟩ <;>
        · rw [inRange_nat hnwo, hout'] at ha
          simp only
          rw [h16]
          omega
      · exact .inr (.inl (.inr (.inr ha)))
    · rcases ha with ha | ha | ha
      · exact .inl (.inl ha)
      · exact .inl (scratch_out hpre hS hrsp ha)
      · exact .inr (unm_of_kept hk1 ha)
    · have he := (regions_ent hpre hS16 hreg hr).2 i hi
      rcases ha with ha | ha | ha
      · exact he.2 (.inl ha)
      · exact he.2 (scratch_out hpre hS hrsp ha)
      · have := hk1 _ he.1
        rw [Option.isNone_iff_eq_none.mp ha] at this
        cases this
    refine ⟨?_, fun h20 ↦ ⟨⟨⟨st1.data, Kraken.label! "posix_memalign"⟩, ⟨st2.data, retOf st1.data⟩,
      ⟨by rw [← hpc1]; exact hr1, rfl, hpc2⟩, hR2, hpc2, hrsp2, by rw [← hg20]; exact h20, trivial,
      by rw [hpc2]; exact .refl _⟩, hwhy (by rw [← hg20]; exact h20)⟩⟩
    · -- `PostP`
      refine ⟨hdf2, hhk1.trans hhk2, σ', ⟨hpost.2.1, hpost.2.2.1, hpost.tail, hown2⟩, ?_⟩
      rw [hg20, hg21]
      rcases hres with ⟨h0, q, -, -, hw, hH, hal, hlv⟩ | ⟨h0, -, hlv⟩
      · have hq : word st2.data.dmem (reg st1.data .rdi) = q := by
          rw [word_of_wordAt hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [hq]
        rw [hrdx] at hH hlv
        rw [hrsi] at hal
        refine .inl ⟨h0, ⟨hH.1, hH.2.1, fun i hi => ?_⟩, ?_, hlv⟩
        · obtain ⟨h1, h2, -⟩ := hH.2.2 i hi
          have h1' : σ0.own (q + BitVec.ofNat 64 i) ∨ Unm m0 (q + BitVec.ofNat 64 i) := by
            rcases h1 with h | h | h
            · exact .inl h
            · exact .inr (unm_of_kept hk1 h)
            · exact h.elim
          refine ⟨h1'.elim .inl fun h => .inr (.inl h), h2, fun hs => ?_⟩
          unfold scratchRet at hs
          rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hs
          exact not_stack hpre h1' (by omega) (by omega)
        · rw [hj]
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans palign.2 (Nat.dvd_of_mod_eq_zero hal))
      · exact .inr ⟨h0, hlv⟩
  · -- the tail call of `malloc`
    intro st ⟨hm, hc, hpc⟩ hr
    have hcA := (cA_spec hc.1).symm
    rw [hv4, hv5] at hcA
    simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hcA
    have hd : st.data.dmem = m0.dmem := hm.dmem_eq_ro hA.wf rfl
    have hrsp : rspOf st.data = rspOf m0 := by
      rw [show rspOf st.data = _ from hm.regs .rsp (.ptr 0 16) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 16 = _
      rw [hb0]
      show rspOf m0 - BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = _
      exact BitVec.sub_add_cancel _ _
    have hrdi : reg st.data .rdi = reg m0 .rdi := (hm.regs .rdi (.var 5) rfl).trans hv5
    have hsv : Saved m0 st.data := by
      refine ⟨fun r hr => ?_, by rw [hd]; exact fun _ h => h⟩
      cases r <;> first
        | exact (hm.regs _ (.var _) rfl).trans (hA.fixed.regs _)
        | cases hr
    have hPc : RtPre rt S σ0 st.data :=
      ProverX64V3Clmul.Runtime.RtPre.of_same hpre hrsp (by rw [hd]; exact fun _ h => h)
        (W := fun _ => False) (by rw [hd]; exact fun _ _ => rfl) (fun _ h => h.elim)
        (fun _ _ _ _ h => h)
    have hpos' : 0 < (reg st.data .rdi).toNat := by rw [hrdi]; exact hpos
    obtain ⟨d, pc⟩ := st
    simp only [Stop.Ok] at hpc
    subst hpc
    have hret : retOf d = retOf m0 := ProverX64V3Clmul.Runtime.retOf_congr hrsp fun i _ => by rw [hd]
    refine Eventually.monoH (eventually_reaches (hmal σ0 d ⟨hPc, hpos', (by call_rule hm.df.trans hdf.df)⟩))
      fun st' ⟨⟨h1, h2, ⟨σ', hal⟩, hdf', hwhy⟩, hR⟩ =>
      ⟨⟨h1.trans hret, by rw [h2, hrsp], ⟨σ', ?_⟩, hdf'⟩,
        fun h0 ↦ ⟨⟨_, List.mem_cons_self, ⟨d, _⟩, st', ⟨hr, rfl, hret⟩, hR, h1.trans hret, h2, h0, trivial, .refl _⟩, hwhy h0⟩⟩
    rw [hrdi] at hal
    exact allocated_of_same hd hrsp hsv
      (fun ha => hj ▸ aligned_of_malloc ha (hj ▸ hcA.1) (hj ▸ hcA.2)) hal

/-- **The entry's walk**: the tail call of `malloc`, or the call of `posix_memalign` and the
return after it. -/
theorem entry_step (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S) (hpm : PosixMemalignSpec rt Sp)
    (hS : Sp + 16 ≤ S) (hpre : RtPre rt S σ0 m0) (hpos : 0 < (reg m0 .rdi).toNat)
    (hdf : CallRule m0) {j : Nat}
    (hj : (reg m0 .rsi).toNat = 2 ^ j) :
    Eventually (Host.step) (Done rt S σ0 m0) ⟨m0, Host.addrOf k⟩ :=
  (entry_stepR (why := True) hp (fun σ m hm ↦ (hmal σ m hm).monoH fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ ↦ trivial⟩)
    (fun σ m hm ↦ (hpm σ m hm).monoH fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ ↦ trivial⟩) hS hpre hpos hdf hj).monoH fun _ h ↦ h.1

end

/-- **`__rust_alloc` with the cause of a null answer**: that of `malloc` or `posix_memalign`. -/
theorem rust_alloc_why [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S Sp : Nat} {why : Prop}
    (hmal : MallocWhy rt S why) (hpm : PosixMemalignWhy rt Sp why) (hS : Sp + 16 ≤ S) (σ : RtState) :
    Spec (Kraken.label! rustAllocLabel) (fun m ↦ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ PowTwo (reg m .rsi).toNat ∧ CallRule m)
      (fun m m' ↦ ((∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (fun p ↦ p.toNat % (reg m .rsi).toNat = 0)) ∧ m'.df = false) ∧ (reg m' .rax = 0 → why)) := by
  rintro m0 ⟨hpre, hpos, ⟨j, hj⟩, hdf⟩
  rw [show Kraken.label! rustAllocLabel = Host.addrOf k from hp.label (j := 0) rfl]
  exact Eventually.monoH (entry_stepR hp hmal hpm hS hpre hpos hdf hj) fun _ ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, fun h0 ↦ (h4 h0).2⟩

/-- **`__rust_alloc` meets `RustAllocSpec`**, from `malloc`'s contract with the same stack and
`posix_memalign`'s with 16 bytes less. -/
theorem rust_alloc_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S Sp : Nat}
    (hmal : MallocSpec rt S) (hpm : PosixMemalignSpec rt Sp) (hS : Sp + 16 ≤ S) :
    RustAllocSpec rt S := by
  rintro σ0 m0 ⟨hpre, hpos, ⟨j, hj⟩, hdf⟩
  rw [show Kraken.label! rustAllocLabel = Host.addrOf k from hp.label (j := 0) rfl]
  exact Eventually.monoH (entry_step hp hmal hpm hS hpre hpos hdf hj) fun _ h => h


end

#guard_axioms rust_alloc_spec

end ProverAsm.Runtime.LibRun.RustAlloc
