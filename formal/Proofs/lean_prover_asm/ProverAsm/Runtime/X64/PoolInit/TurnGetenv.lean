module

public import ProverAsm.Runtime.X64.PoolInit.TurnTest
public import ProverAsm.Runtime.X64.PoolInit.TurnEntry
public import ProverAsm.Runtime.X64.Spawn.Contract

/-!
# The read of `RUST_MIN_STACK` (x86-64)

- `turn_getenv`: the call of `getenv`'s closure (`Getenv0Spec`) in a turn: the frame but for the 24 bytes of the answer, the
  turn's blocks and the kept statics are as they were, `ENV_LOCK` is free again;
- `read_min`: from directive `153` to `227` with the default stack size `2 MiB`, where the variable is not set; or to `189`
  with the variable's value (`AtValue`), before the code that parses it; or a stop. `AtValue` is a case, not an assumption.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

@[expose] public section

/-- **A GOT slot that the run only reads**, holding its function: a fact of the loaded image. -/
def SlotRead [Kraken.Labels] (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) (l : Label) : Prop :=
  ReadOnly Sc σ c P tb m (gotAddr l, 8) ∧ WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat

/-- **At `189` with a value of the variable**: its bytes `n` at `q`, a block of the turn's if there are any. -/
structure AtValue [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat)
    (m : MachineData) (p wp : BitVec 64) (i : Nat) (σ1 : RtState) (tbs : Nat → BitVec 64) (Bs R : List Topo.Blk)
    (L : List (Nat × Nat)) (q : BitVec 64) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 189)
  rsp : rspOf st.data = fb m + 8#64
  at_ : NameAt rt Sc σ c P tb off T m p wp i σ1 tbs (bufBlk q n ++ Bs) R L st.data
  len : n < 2 ^ 63
  vec : VecAt st.data.dmem (fb m + BitVec.ofNat 64 56) q n n
  map : Mapped st.data.dmem q n
  nw : NoWrap q n

end

public section

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m : MachineData} {Bs R : List Topo.Blk} {L : List (Nat × Nat)}

/-- A call of a function that may stop. -/
theorem call_or_stop {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : SpecOrStop entry P Q) {s : MachineState} (hpc : s.pc = entry) (hP : P s.data) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧
      Q s.data st.data) ∨ AtStop st) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

omit [Host] in
/-- A slot apart from the frame's `n` bytes at `o` and from `ENV_LOCK`, as `getenv`'s closure asks. -/
theorem slot_ok [Kraken.Labels] {d : MachineData} {l : Label} {o n : Nat} (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) (hr : rspOf d = fb m)
    (hl : SlotRead Sc σ c P tb m l) (h0 : 0 < n) (hn : o + n ≤ 744) :
    SlotOk σ1 Sc d l [(fb m + BitVec.ofNat 64 o, n), (envLock, 12)] := by
  obtain ⟨hf, hst⟩ := ro_apart h hs hl.1
  refine ⟨hi.ro_word hl.1 hl.2, hi.ro_bytes h hr hl.1, fun w hw ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact hf o n h0 hn
  · exact hst (addrOf envLockLabel, 12) (by simp [stdStatics]) (show 0 < 12 by decide)

/-- **The call of `getenv`'s closure** in a turn, its answer at `56` of the frame, the key at `248`. -/
theorem turn_getenv (hget : Getenv0Spec rt Sc) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hslot : ∀ l ∈ ["getenv", "strlen"], SlotRead Sc σ c P tb m l) (hL : ∀ x ∈ L, x.1 ∈ nameOs) {st : MachineState}
    (hpc : st.pc = Kraken.label! getenv0Label) (hr : rspOf st.data = fb m)
    (hdi : reg st.data .rdi = fb m + BitVec.ofNat 64 56) (hsi : reg st.data .rsi = fb m + BitVec.ofNat 64 248)
    (hkey : WordAt st.data.dmem (fb m + BitVec.ofNat 64 262) 1 0)
    (a : NameAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R L st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = retOf st.data ∧ rspOf st'.data = fb m + 8#64 ∧
      ∃ σ2 R' blk, NameAt rt Sc σ c P tb off T m p wp i σ2 tbs (blk ++ Bs) R' L st'.data ∧
        EnvValue st'.data.dmem (fb m + BitVec.ofNat 64 56) blk)) st := by
  have hi0 : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs ([] ++ Bs) R st.data := a.turn
  have hlm : (addrOf envLockLabel, 12) ∈ stdStatics tb := by simp [stdStatics]
  have hfo : OutOk σ1 Sc st.data (fb m + BitVec.ofNat 64 56) 24 :=
    a.turn.frame_out h hr (by decide) (by decide) (by decide)
  have hko := (a.turn.frame_out h hr (o := 248) (n := 15) (by decide) (by decide) (by decide)).1
  have hso : OutOk σ1 Sc st.data envLock 12 := a.turn.std_out h hs hr hlm
  have hzero : st.data.dmem.get? (fb m + BitVec.ofNat 64 248 + BitVec.ofNat 64 14) = some 0 := by
    have := hkey.byte (i := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [addr_add]
    exact this
  have hfs : ∀ {o n : Nat}, o + n ≤ 744 → o < 744 → ∀ q, InRange (fb m + BitVec.ofNat 64 o) n q → ¬ InRange envLock 12 q :=
    fun h1 h2 q hq hc ↦ frame_std h hs h1 h2 hq ⟨_, hlm, hc⟩
  refine (call_or_stop (hget σ1) hpc ⟨a.turn.entry (take := []) h hs hr, by rw [hdi]; exact hfo, hso, ?_, a.vals.lock,
    ⟨14, by rw [hsi]; exact hko, by rw [hsi]; exact hzero, fun j hj ↦ ?_⟩, fun l hl ↦ ?_⟩).mono fun st' h' ↦ ?_
  · rw [hdi]
    exact apart_of_inRange (by decide) (by decide) hfo.1.2.1 hso.1.2.1 (hfs (by decide) (by decide))
  · rw [hsi]
    exact hfs (o := 248) (n := 15) (by decide) (by decide) _ (inRange_ofNat hj (by omega))
  · rw [hdi]
    exact slot_ok h hs a.turn hr (hslot l hl) (by decide) (by decide)
  rcases h' with ⟨hpc', hr', σ2, blk, he, hlock, hval⟩ | h'
  · rw [hdi] at he hval
    have hG : ∀ q, (InRange (fb m + BitVec.ofNat 64 56) 24 q ∨ InRange envLock 12 q) → TurnW Sc tb m q := fun q hq ↦
      hq.elim (frame_turnW h (by decide) (by decide) (by decide)) fun hq ↦ .inr ⟨_, hlm, hq⟩
    obtain ⟨R', ht⟩ := hi0.call h hs hr he hG fun _ _ ↦ not_inBlks_nil
    -- the kept statics but for `ENV_LOCK`
    have hstd : ∀ r ∈ stdStatics tb, Apart (addrOf envLockLabel) 12 r.1 r.2 → ∀ q, InRange r.1 r.2 q →
        st'.data.dmem.get? q = st.data.dmem.get? q := fun r hr2 hap q hq ↦ hi0.std_keep h hs hr he ⟨r, hr2, hq⟩ fun hc ↦
      hc.elim (fun hc ↦ frame_std h hs (by decide) (by decide) hc ⟨r, hr2, hq⟩)
        (off_of_apart hap (hs.std _ hlm).2.1 (hs.std r hr2).2.1 hq)
    have hpw := hs.apart
    simp only [stdStatics, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      at hpw
    obtain ⟨-, -, ⟨hdl, -⟩, ⟨-, -, hhk⟩, -⟩ := hpw
    obtain ⟨⟨h2, b, hb, h3⟩, f, h4, h5⟩ := (⟨a.vals.hooks, a.vals.dlsym⟩ : _ ∧ _)
    have hks := hstd (spawnHooksCell tb, 16) (by simp [stdStatics]) hhk
    have hds := hstd (addrOf minStackDlsymLabel, 8) (by simp [stdStatics]) (Or.symm hdl)
    refine .inr ⟨hpc', by rw [hr', hr], σ2, R', blk, ⟨ht, ⟨hlock,
      ⟨word_blk0 (n := 16) (by decide) (by decide) hks h2, b, hb,
        word_blk (o := 8) (n := 16) (by decide) (by decide) hks h3⟩, f,
      word_blk0 (n := 8) (by decide) (by decide) hds h4, h5⟩, fun x hx ↦ (a.words x hx).of_agree fun j hj ↦ ?_,
      (he.post.1.1 .r13 rfl).trans a.r13⟩, hval⟩
    have hx' := hL x hx
    have hq : InRange (fb m + BitVec.ofNat 64 x.1) 8 (fb m + BitVec.ofNat 64 x.1 + BitVec.ofNat 64 j) :=
      inRange_ofNat hj (by omega)
    have hle := name_le hx'
    have hlt : x.1 < 744 := by omega
    refine hi0.frame_keep h hr he ?_ fun hc ↦ hc.elim (fun hc ↦ ?_) fun hc ↦ frame_std h hs hle hlt hq ⟨_, hlm, hc⟩
    · rw [addr_add]; exact inRange_ofNat (by omega) (by omega)
    · have e1 := (fb_in h.rtp hle hlt).1 hq
      have e2 := (fb_in h.rtp (o := 56) (n := 24) (by decide) (by decide)).1 hc
      have : ∀ o ∈ nameOs, 80 ≤ o := by decide
      have := this _ hx'
      omega
  · exact .inl h'

/-- **The read of `RUST_MIN_STACK`**, from directive `153`. -/
theorem read_min (hp : Placed code k) (hdk : DfKept) (hget : Getenv0Spec rt Sc) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) (hmask : ReadOnly Sc σ c P tb m (addrOf nulMask, 16))
    (hal : (addrOf nulErrorLabel).toNat % 4 = 0) (hslot : ∀ l ∈ ["getenv", "strlen"], SlotRead Sc σ c P tb m l)
    (hL : ∀ x ∈ L, x.1 ∈ nameOs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 153))
    (hr : rspOf st.data = fb m + 8#64) (h14 : reg st.data .r14 = fb m + BitVec.ofNat 64 248)
    (a : NameAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R L st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = Host.addrOf (k + 227) ∧ rspOf st'.data = fb m + 8#64 ∧ reg st'.data .r8 = BitVec.ofNat 64 2097152 ∧
        ∃ σ2 R', NameAt rt Sc σ c P tb off T m p wp i σ2 tbs Bs R' L st'.data) ∨
      ∃ σ2 R' q n, AtValue k rt Sc σ c P tb off T m p wp i σ2 tbs Bs R' L q n st') st := by
  refine Eventually.bind (to_getenv hp hdk h hs hmask hal hL hpc hr h14 a) fun st1 ⟨a1, h1⟩ ↦ ?_
  rcases h1 with ⟨hpc1, hr1, h81⟩ | ⟨hpc1, hret, hr1, hdi, hsi, hkey⟩
  · exact .done _ (.inr (.inl ⟨hpc1, hr1, h81, σ1, R, a1⟩))
  refine Eventually.bind (turn_getenv hget h hs hslot hL hpc1 hr1 hdi hsi hkey a1) fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨hpc2, hr2, σ2, R', blk, a2, hval⟩
  · exact .done _ (.inl h2)
  rw [hret] at hpc2
  rcases hval with ⟨rfl, hw⟩ | ⟨q, n, hn, rfl, hv, hm, hw⟩
  · let env : Env := Env.ofMachine st2.data [(fb m, 744)] (fun _ ↦ 0) 0
    have hm0 : Match env unsetS st2.data := by
      have hb : Match env (init [744] [(.rsp, .ptr 0 8)]) st2.data :=
        match_ofMachine ⟨rfl, trivial⟩ ⟨hr2.trans (rsp8 rfl).symm, trivial⟩ trivial trivial trivial
      exact hb.withKnownBytes (known_word (x := 2 ^ 64 - 1) hw (by decide) rfl)
    refine (turn_walk hp hdk h hs hpc2 a2.turn a2.vals wZ4 (env := env) (Us := []) (Rs := []) rfl rfl (fun r _ h ↦ h)
      nofun .nil nofun (fun _ _ ↦ not_inBlks_nil) hm0 (by
        intro lf hlf
        simp only [List.mem_singleton] at hlf
        subst hlf; trivial) rfl wZ4_ok (fun x hx ↦ ⟨hL x hx, name_le (hL x hx)⟩) a2.words).mono
      fun st3 ⟨lf, hlf, hh, hi3, hv3, hw3, _⟩ ↦ ?_
    simp only [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨g1, g2, g3⟩ := wZ4_regs
    exact .inr (.inl ⟨hh.2.2, (hh.1.regs _ _ g1).trans (rsp8 rfl), hh.1.regs _ _ g3, σ2, R', hi3, hv3, hw3,
      (hh.1.regs _ _ g2).trans a2.r13⟩)
  · exact .done _ (.inr (.inr ⟨σ2, R', q, n, hpc2, hr2, a2, hn, hv, hm, hw⟩))

end

#guard_axioms read_min

end ProverAsm.Runtime.X64.PoolInit
