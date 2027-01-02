module

public import ProverAsm.Runtime.X64.Eprint.FmtTo
public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Runtime.Trace
public import ProverX64V3Clmul.Runtime.CallThen
import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Heavy

/-!
# A message on `stderr`: the runs from a state, and one given execution

The premises of `Main.lean` for `core::fmt::write`, from the library's contracts and those of the functions of the message's arguments.

- `message`: a template and its arguments as a `Message`, `Shape` what the host's layout and the caller give of it.
- **`fmtWriteSpec`**: `FmtWriteSpec`, where each call of `write` returns and the library's state bounds the results `EINTR` (`Retries`).
- **`fmtWriteEnds`**: in one given execution, with contracts that say of a call of `write` only what holds if it returns (`CallThen`), and nothing
  of how often `EINTR` comes: `core::fmt::write` returns as `WritePost` says, or a call of `write` for the descriptor 2 has no return
  (`WriteBlocked`), or after each place there is one more such call with `EINTR` (`WriteEndless`). `FmtWriteOn` instead has "it never returns"
  as its second case, with no cause.

`keeps_runs` and `keeps_at` are the two sets of ends.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.DispKit (Runs BackFrom Trace CallThen eventually_runsBy)

@[expose] public section

/-- **An argument's function meets its contract**, for the library's contracts, each writer and each set of ends. -/
def ArgOk [Host] (rt : Runtime) (Cm : Hrk.CallRel) (U : AskRel) (I : RtState → DataMem → Nat → Prop) (S : Nat) (e : BitVec 64) (x : Arg) : Prop :=
  ∀ (a : BitVec 64) (top : Nat) (E D : Nat → Kept → MachineState → Prop), Keeps rt Cm U I e top E D → ArgSpec E rt S e a top x

/-- **The message** of the pieces `ps` at `T` and the arguments `xs` at `A`. -/
def message [Host] (T A : BitVec 64) (ps : List FmtPiece) (xs : List Arg) : Message where
  tpl := T
  args := A
  foot p := InRange T (fmtTemplate ps).length p ∨ (∃ j < xs.length, InRange (argAt A j) 16 p) ∨ ∃ x ∈ xs, x.foot p
  Is d := BytesAt d T (fmtTemplate ps) ∧ NoWrap T (fmtTemplate ps).length ∧
    (∀ j x, xs[j]? = some x → WordAt d (argAt A j) 8 x.val.toNat ∧ WordAt d (argAt A j + 8#64) 8 (addrOf x.fn).toNat ∧ NoWrap (argAt A j) 16) ∧ ∀ x ∈ xs, x.Is d
  frame d d' h hf := by
    refine ⟨fun i hi ↦ (hf _ (.inl (inRange_at h.2.1 hi))).trans (h.1 i hi), h.2.1, fun j x hx ↦ ?_, fun x hx ↦
      x.frame d d' (h.2.2.2 x hx) fun p hp ↦ hf p (.inr (.inr ⟨x, hx, hp⟩))⟩
    obtain ⟨h1, h2, h3⟩ := h.2.2.1 j x hx
    have hj : j < xs.length := (List.getElem?_eq_some_iff.mp hx).1
    refine ⟨h1.of_agree fun i hi ↦ hf _ (.inr (.inl ⟨j, hj, inRange_at h3 (by omega)⟩)), h2.of_agree fun i hi ↦ ?_, h3⟩
    rw [show argAt A j + 8#64 + BitVec.ofNat 64 i = argAt A j + BitVec.ofNat 64 (8 + i) from addr_add _ _ _]
    exact hf _ (.inr (.inl ⟨j, hj, inRange_at h3 (by omega)⟩))

/-- The template has literals of 1 to 127 bytes and an argument for each place, and the arguments' address is even. -/
structure Shape (A : BitVec 64) (ps : List FmtPiece) (xs : List Arg) : Prop where
  ok : ∀ p ∈ ps, p.ok = true
  count : fmtArgCount ps ≤ xs.length
  even : A.toNat % 2 = 0

/-- **At the place `i` the execution `t` enters `write` for the descriptor 2, with RSP below that of `m`, and no later place is a return of
this call.** -/
def WriteBlocked [Host] (t : Nat → MachineState) (m : MachineData) (i : Nat) : Prop :=
  ∃ c, (rspOf c).toNat + 8 < (rspOf m).toNat ∧ reg c .rdi = 2#64 ∧ t i = ⟨c, Kraken.label! "write"⟩ ∧ ∀ j, i < j → ¬ BackFrom c (t j)

/-- **At the place `i` the execution `t` enters `write` for the descriptor 2, with RSP below that of `m`, and at a later place it is at this
call's return with `EINTR`.** -/
def WriteAsks [Host] (t : Nat → MachineState) (m : MachineData) (e : BitVec 64) (i : Nat) : Prop :=
  ∃ c r j, i < j ∧ (rspOf c).toNat + 8 < (rspOf m).toNat ∧ reg c .rdi = 2#64 ∧ t i = ⟨c, Kraken.label! "write"⟩ ∧ t j = ⟨r, retOf c⟩ ∧ FailedIntr e r

/-- **After each place from `p` on, there is one more call of `write` with `EINTR`.** -/
def WriteEndless [Host] (t : Nat → MachineState) (p : Nat) (m : MachineData) (e : BitVec 64) : Prop :=
  ∀ N, ∃ i, N ≤ i ∧ p ≤ i ∧ WriteAsks t m e i

/-- **`core::fmt::write` in the execution `t`, with each of its ends named**: the return as in `FmtWriteOn`, a call of `write` with no return,
or `EINTR` for ever. -/
def FmtWriteEnds [Host] (t : Nat → MachineState) (rt : Runtime) (S : Nat) (e : BitVec 64) (M : Message) : Prop :=
  ∀ σ m i, WritePre rt S σ M m → t i = ⟨m, Kraken.label! fmtWriteLabel⟩ →
    (∃ j, i < j ∧ BackFrom m (t j) ∧ WritePost rt S σ e (WriteAt t i j) m (t j).data) ∨ (∃ k, i ≤ k ∧ WriteBlocked t m k) ∨ WriteEndless t i m e

/-- The calls of `write` that `t` has made between `p` and `i`, each with RSP below `top` and its return at `i` at the latest. -/
def KeptAt [Host] (t : Nat → MachineState) (p i top : Nat) : Kept := fun c r ↦
  (rspOf c).toNat + 8 < top ∧ ∃ a b, p ≤ a ∧ a < b ∧ b ≤ i ∧ t a = ⟨c, Kraken.label! "write"⟩ ∧ t b = ⟨r, retOf c⟩ ∧ rspOf r = rspOf c + 8#64

/-- The ends in the execution `t`: from each place in `B` at which `t` has made the calls `F`, a place with `G` follows. -/
def LaterF [Host] (t : Nat → MachineState) (p top : Nat) (G B : Nat → Prop) (F : Kept) (st : MachineState) : Prop :=
  ∀ i, p ≤ i → t i = st → B i → F.Le (KeptAt t p i top) → ∃ k, i ≤ k ∧ G k

/-- The ends in the runs from `s0`: a state with `G`, if the calls `F` are on a run to it. -/
def OnRuns [Host] (s0 : MachineState) (G : MachineState → Prop) (F : Kept) (st : MachineState) : Prop :=
  ¬ Runs Host.exe s0 st ∨ (F.Le (WriteOn s0 st) → G st)

end

public section

variable [Host] {rt : Runtime} {R : Retries rt} {S S0 k ka ki kf : Nat} {e : BitVec 64} {t : Nat → MachineState} {p top : Nat} {G : Nat → Prop}
  {T A : BitVec 64} {ps : List FmtPiece} {xs : List Arg}

/-- **The ends for the runs from `s0`.** -/
theorem keeps_runs {s0 : MachineState} {G : MachineState → Prop} :
    Keeps rt Comes R.Lowers R.Left e top (fun _ ↦ OnRuns s0 G) (fun _ ↦ OnRuns s0 G) where
  up hl _ h := h.imp_right fun h hF ↦ h (hl.trans hF)
  start h _ := (R.total _ _ h).imp fun _ h ↦ ⟨h, fun _ _ h ↦ h⟩
  frame h h' := R.frame _ _ _ _ h h'
  down hu hi h := let ⟨n', h1, h2⟩ := hu _ hi; h n' h1 h2
  call {n F st P} hl _ _ h hc := by
    by_cases hr : Runs Host.exe s0 st
    swap
    · exact .done _ (.inl hr)
    refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).bind fun r ⟨⟨h1, h2⟩, h3⟩ ↦ ?_
    refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (hc r h1 h2 (OnRuns s0 G) (fun _ _ h ↦ h) fun _ _ _ h ↦ h)).mono fun s ⟨h4, h5⟩ ↦
      h4.imp_right fun h4 hF ↦ h4 fun c r' h6 ↦ h6.elim (hF c r') ?_
    rintro ⟨rfl, rfl⟩
    have e1 : (⟨st.data, Kraken.label! "write"⟩ : MachineState) = st := congrArg (fun q ↦ (⟨st.data, q⟩ : MachineState)) hl.symm
    have e2 : (⟨r.data, retOf st.data⟩ : MachineState) = r := congrArg (fun q ↦ (⟨r.data, q⟩ : MachineState)) h1.symm
    unfold WriteOn
    rw [e1, e2]
    exact ⟨hr, h3, h5⟩

private theorem laterF_of (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) {B : Nat → Prop} (hB : ∀ i j, i ≤ j → B i → B j) {F : Kept} {s : MachineState}
    (h : Eventually (step1 Host.exe) (LaterF t p top G B F) s) : LaterF t p top G B F s := fun i hp hi hb hF ↦ by
  obtain ⟨j, h1, h2⟩ := h.along_trace ht hbase hi
  obtain ⟨k, h3, h4⟩ := h2 j (Nat.le_trans hp h1) rfl (hB i j h1 hb) (hF.trans fun _ _ ⟨hx, a, b, g1, g2, g3, g4⟩ ↦ ⟨hx, a, b, g1, g2, by omega, g4⟩)
  exact ⟨k, Nat.le_trans h1 h3, h4⟩

/-- **The ends for one given execution.** `N` is a place after which no call of `write` returns with `EINTR`. -/
theorem keeps_at (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) {m : MachineData} {N : Nat} (hN : ∀ j, N ≤ j → p ≤ j → ¬ WriteAsks t m e j)
    (hG : ∀ i, p ≤ i → WriteBlocked t m i → G i) :
    Keeps rt (CallThen t) (fun _ _ _ _ ↦ True) (fun _ _ _ ↦ True) e (rspOf m).toNat (fun n ↦ LaterF t p (rspOf m).toNat G fun i ↦ N ≤ i + n)
      (fun n ↦ LaterF t p (rspOf m).toNat G fun i ↦ n ≠ 0 ∧ N ≤ i + (n - 1)) where
  up hl _ h i hp hi hb hF := h i hp hi hb (hl.trans hF)
  start _ n := ⟨n, trivial, fun _ _ h ↦ h⟩
  frame _ _ := trivial
  down {_ _ _ _ n F st} _ _ h := .done _ fun i hp hs hc hF ↦
    laterF_of ht hbase (fun _ _ _ _ ↦ by omega) (h (n - 1) (by omega) trivial) i hp hs hc.2 hF
  call {n F st P} hl hdi hx h hc := by
    refine .done _ fun i hp hi hb hF ↦ ?_
    have hs : st = ⟨st.data, Kraken.label! "write"⟩ := congrArg (fun q ↦ (⟨st.data, q⟩ : MachineState)) hl
    rcases h i hi with ⟨j, hij, h1, h2, h3⟩ | hn
    swap
    · exact ⟨i, Nat.le_refl _, hG i hp ⟨st.data, hx, hdi, hi.trans hs, hn⟩⟩
    have hr : t j = ⟨(t j).data, retOf st.data⟩ := congrArg (fun q ↦ (⟨(t j).data, q⟩ : MachineState)) h1
    have hF' : (F.add st.data (t j).data).Le (KeptAt t p j (rspOf m).toNat) := fun c r h ↦ by
      rcases h with h | ⟨rfl, rfl⟩
      · obtain ⟨g0, a, b, g1, g2, g3, g4⟩ := hF c r h
        exact ⟨g0, a, b, g1, g2, by omega, g4⟩
      · exact ⟨hx, i, j, hp, hij, Nat.le_refl _, hi.trans hs, hr, h2⟩
    have hc := hc (t j) h1 ⟨h2, h3⟩
    obtain ⟨k, h4, h5⟩ : ∃ k, j ≤ k ∧ G k := by
      by_cases ha : FailedIntr e (t j).data
      · have hlt := Nat.lt_of_not_ge fun h ↦ hN i h hp ⟨st.data, _, j, hij, hx, hdi, hi.trans hs, hr, ha⟩
        exact laterF_of (B := fun i ↦ n ≠ 0 ∧ N ≤ i + (n - 1)) ht hbase (fun _ _ _ h ↦ ⟨h.1, by omega⟩)
          (hc _ (fun _ _ h i hp hi hb hF ↦ h i hp hi (by omega) hF) fun _ _ _ h ↦ h) j (by omega) rfl ⟨by omega, by omega⟩ hF'
      · exact laterF_of (B := fun i ↦ N ≤ i + n) ht hbase (fun _ _ _ _ ↦ by omega) (hc _ (fun _ _ h ↦ h) fun h ↦ absurd h ha) j (by omega) rfl (by omega) hF'
    exact ⟨k, by omega, h5⟩

/-! ## `core::fmt::write` -/

omit [Host] in
/-- The entry for a message of pieces and arguments. -/
theorem WritePre.fmtTo [Host] {σ : RtState} {m : MachineData} (hM : Shape A ps xs) (h : WritePre rt S σ (message T A ps xs) m) :
    FmtToPre rt S σ (reg m .rdi) (rspOf m).toNat ps xs m := by
  obtain ⟨g1, g2, g3, g4⟩ := h.msg.is
  have hf : ∀ p, (message T A ps xs).foot p → Unwritten σ S (writerRegions (reg m .rdi)) m p := h.msg.foot
  refine ⟨h.writer, Nat.le_refl _, rfl, h.rsi, by rw [h.rcx]; exact hM.even, ?_⟩
  rw [h.rcx, h.rdx]
  refine ⟨g1, ⟨g2, fun i hi ↦ hf _ (.inl (inRange_at g2 hi))⟩, hM.ok, hM.count, fun j x hx ↦ ?_, fun x hx ↦ ⟨g4 x hx, fun p hp ↦ hf p (.inr (.inr ⟨x, hx, hp⟩))⟩⟩
  obtain ⟨g5, g6, g7⟩ := g3 j x hx
  rw [Nat.zero_add]
  exact ⟨g5, g6, g7, fun i hi ↦ hf _ (.inr (.inl ⟨j, (List.getElem?_eq_some_iff.mp hx).1, inRange_at g7 hi⟩))⟩

omit [Host] in
theorem WriterPost.write [Kraken.Labels] {σ : RtState} {m m' : MachineData} {F K : Kept} (hl : F.Le K) (h : WriterPost rt S σ e (reg m .rdi) F m m') :
    WritePost rt S σ e K m m' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.imp id fun h ↦ ⟨h.1, h.2.1, h.2.2.mono hl⟩⟩

/-- **The writer's code** and its constants: `core::fmt::write`, `write_str`, `write_all` and `is_interrupted`. -/
structure WriterCode (kf k ka ki : Nat) : Prop where
  image : WriterImage
  fmt : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtWrite.code kf
  str : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.StderrWriteStr.code k
  all : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.StderrWriteAll.code ka
  intr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki

/-- `core::fmt::write` for each set of ends. -/
theorem fmt_through {Cm : Hrk.CallRel} {U : AskRel} {I : RtState → DataMem → Nat → Prop} {Sa : Nat} {σ : RtState} {a : BitVec 64}
    {E D : Nat → Kept → MachineState → Prop} (K : Keeps rt Cm U I e top E D) (W : WriteCalls rt Cm U S0 e) (hC : WriterCode kf k ka ki)
    (hS : 112 + Sa ≤ S) (hSa : 112 + S0 ≤ Sa) (hxs : ∀ x ∈ xs, ArgOk rt Cm U I Sa e x) :
    Through E fmtWriteLabel (FmtToPre rt S σ a top ps xs) (WriterPost rt S σ e a) :=
  fmtTo_through hC.image hS hC.fmt (fun _ ↦ writeStr_through K W hC.image hSa hC.str hC.all hC.intr) fun x hx ↦ hxs x hx a top E D K

/-- **The premise of `eprint_cause` for `core::fmt::write`**, where the library's state bounds the results `EINTR`. -/
theorem fmtWriteSpec {Sa : Nat} (W : WriteCalls rt Comes R.Lowers S0 e) (hC : WriterCode kf k ka ki) (hS : 112 + Sa ≤ S) (hSa : 112 + S0 ≤ Sa)
    (hM : Shape A ps xs) (hxs : ∀ x ∈ xs, ArgOk rt Comes R.Lowers R.Left Sa e x) : FmtWriteSpec rt S e (message T A ps xs) := fun σ m hw ↦ by
  have h := fmt_through (top := (rspOf m).toNat) (σ := σ) (a := reg m .rdi)
    (keeps_runs (s0 := ⟨m, Kraken.label! fmtWriteLabel⟩)
      (G := fun st ↦ BackFrom m st ∧ WritePost rt S σ e (WriteOn ⟨m, Kraken.label! fmtWriteLabel⟩ st) m st.data)) W hC hS hSa hxs m (hw.fmtTo hM) 0
    (fun _ _ ↦ False) fun _ _ r _ hb hq ↦ .done _ (.inr fun hl ↦ ⟨hb, hq.write hl⟩)
  exact (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun st ⟨h1, h2⟩ ↦ h1.resolve_left (fun h ↦ h h2) fun _ _ h ↦ h.elim

/-- **`core::fmt::write` in one given execution, with each of its ends named.** -/
theorem fmtWriteEnds {Sa : Nat} (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (W : WriteCalls rt (CallThen t) (fun _ _ _ _ ↦ True) S0 e) (hC : WriterCode kf k ka ki)
    (hS : 112 + Sa ≤ S) (hSa : 112 + S0 ≤ Sa) (hM : Shape A ps xs)
    (hxs : ∀ x ∈ xs, ArgOk rt (CallThen t) (fun _ _ _ _ ↦ True) (fun _ _ _ ↦ True) Sa e x) :
    FmtWriteEnds t rt S e (message T A ps xs) := fun σ m i hw hi ↦ by
  by_cases he : WriteEndless t i m e
  · exact .inr (.inr he)
  obtain ⟨N, hN⟩ : ∃ N, ∀ j, N ≤ j → i ≤ j → ¬ WriteAsks t m e j := Classical.byContradiction fun h ↦
    he fun N ↦ Classical.byContradiction fun h' ↦ h ⟨N, fun j h1 h2 h3 ↦ h' ⟨j, h1, h2, h3⟩⟩
  let G : Nat → Prop := fun j ↦ (i < j ∧ BackFrom m (t j) ∧ WritePost rt S σ e (WriteAt t i j) m (t j).data) ∨ WriteBlocked t m j
  have h := fmt_through (σ := σ) (a := reg m .rdi) (keeps_at (rt := rt) (G := G) ht hbase hN fun _ _ ↦ .inr) W hC hS hSa hxs m (hw.fmtTo hM) N
    (fun _ _ ↦ False) fun n' F' r _ hb hq ↦ .done _ fun j hj hs _ hF ↦ ⟨j, Nat.le_refl _, .inl ?_⟩
  · obtain ⟨k, h1, h2⟩ := laterF_of ht hbase (fun _ _ _ _ ↦ by omega) h i (Nat.le_refl _) hi (Nat.le_add_left _ _) fun _ _ h ↦ h.elim
    exact h2.elim (fun h ↦ .inl ⟨k, h⟩) fun h ↦ .inr (.inl ⟨k, h1, h⟩)
  · have hne : i ≠ j := fun h ↦ by
      have h1 := hb.2
      rw [← hs, ← h, hi] at h1
      bv_omega
    refine ⟨by omega, hs ▸ hb, hs ▸ hq.write fun c r' h ↦ ?_⟩
    obtain ⟨g0, a, b, g1, g2, g3, g4, g5, g6⟩ := hF c r' h
    refine ⟨a, b, g1, g2, Nat.lt_of_le_of_ne g3 fun h ↦ ?_, g4, g5⟩
    have h1 := hb.2
    rw [← hs, ← h, g5] at h1
    have h2 : rspOf c = rspOf m := by
      have : rspOf c + 8#64 = rspOf m + 8#64 := g6.symm.trans h1
      bv_omega
    rw [h2] at g0
    omega

end

#guard_axioms fmtWriteSpec
#guard_axioms fmtWriteEnds

end ProverAsm.Runtime.Eprint
