module

public import ProverAsm.Runtime.X64.PoolInit.TurnIdWalks
public import ProverAsm.Runtime.X64.PoolInit.TurnTest

/-!
# From the least stack size to `Thread::new` (x86-64)

- `keep_min`: directives `227` to `231`, the default or the parsed stack size kept in `MIN`;
- `draw_id`: directives `231` to `Thread::new`'s call (`AtNew`): the thread's id drawn from the counter, the stack size
  kept in the frame at `168`; or the ids are used up, and the machine stops (`IdExhaustedAt`, which has the counter's value).

**A premise**: `IdExhaustedAt k E`, at the call of the pinned function `ThreadId::new::exhausted`, with the counter's value known, the run reaches `E`. It holds at once if `E` has the function's
entry.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverAsm.Runtime.Spawn (threadNewLabel)
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

@[expose] public section

/-- `std::thread::ThreadId::new::exhausted`. -/
def idExhaustedLabel : Label := "_RNvNvMNtNtCs8ZKwes1zzDd_3std6thread2idNtB4_8ThreadId3new9exhausted"

/-- **The thread ids used up: the machine reaches `E`**, from the function's entry with 16 bytes of stack. A premise about pinned code
whose text is not in the package. -/
def IdExhaustedStops [Host] (E : MachineState → Prop) : Prop :=
  ∀ st : MachineState, st.pc = Kraken.label! idExhaustedLabel → 16 ≤ (rspOf st.data).toNat →
    (rspOf st.data).toNat + 8 ≤ 2 ^ 64 → Mapped st.data.dmem (rspOf st.data - 16#64) 24 → Eventually (step1 Host.exe) E st

/-- **The thread ids are used up**: the closure at `k` is at its call of the function, and std's counter of the thread ids holds the last value of its 8 bytes, `2 ^ 64 - 1`, which the code has just compared. -/
def IdsUsedUp [Host] (k : Nat) (st : MachineState) : Prop :=
  st.pc = Kraken.label! idExhaustedLabel ∧ retOf st.data = Host.addrOf (k + 630) ∧ WordAt st.data.dmem (addrOf threadIdCounterLabel) 8 18446744073709551615

/-- **`IdExhaustedStops` with the counter's value.** -/
def IdExhaustedAt [Host] (k : Nat) (E : MachineState → Prop) : Prop :=
  ∀ st : MachineState, IdsUsedUp k st → 16 ≤ (rspOf st.data).toNat →
    (rspOf st.data).toNat + 8 ≤ 2 ^ 64 → Mapped st.data.dmem (rspOf st.data - 16#64) 24 → Eventually (step1 Host.exe) E st

/-- **At `Thread::new`'s call**: the name at `656` of the frame, the stack size `v` at `168`, the next thread's number in
R13. -/
structure AtNew [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat)
    (m : MachineData) (p wp : BitVec 64) (i : Nat) (σ1 : RtState) (tbs : Nat → BitVec 64) (Bs R : List Topo.Blk)
    (L : List (Nat × Nat)) (D : BitVec 64 → Option UInt8) (v : Nat) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! threadNewLabel
  ret : retOf st.data = Host.addrOf (k + 244)
  rsp : rspOf st.data = fb m
  rsi : reg st.data .rsi = fb m + BitVec.ofNat 64 656
  r13 : reg st.data .r13 = BitVec.ofNat 64 (i + 1)
  r14 : reg st.data .r14 = fb m + BitVec.ofNat 64 248
  turn : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R st.data
  vals : StdVals 1 tb st.data.dmem
  words : FrameWords m st.data ((168, v) :: L)
  text : ∀ q, InBlks Bs q → st.data.dmem.get? q = D q

end

public section

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp : BitVec 64} {off T i v : Nat}
  {tbs : Nat → BitVec 64} {m : MachineData} {Bs R : List Topo.Blk} {L : List (Nat × Nat)}
  {D : BitVec 64 → Option UInt8}

theorem IdExhaustedStops.at {E : MachineState → Prop} (h : IdExhaustedStops E) : IdExhaustedAt k E := fun st hu ↦ h st hu.1

/-- **The least stack size kept.** -/
theorem keep_min (hp : NativeRustcX64.Placed code k) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hL : ∀ x ∈ L, x.1 ∈ nameOs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 227))
    (hr : rspOf st.data = fb m + 8#64) (h8 : reg st.data .r8 = BitVec.ofNat 64 spawnDefaultStack)
    (a : NameAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R L D st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 231) ∧ rspOf st'.data = fb m + 8#64 ∧
      reg st'.data .r14 = fb m + BitVec.ofNat 64 248 ∧ reg st'.data .r8 = reg st.data .r8 ∧
      NameAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R L D st'.data ∧
      WordAt st'.data.dmem (addrOf spawnMinLabel) 8 (spawnDefaultStack + 1)) st := by
  let env : Env := Env.ofMachine st.data [(fb m, 744), (addrOf spawnMinLabel, 8)] (fun _ ↦ reg st.data .r8) 0
  have hmem : (addrOf spawnMinLabel, 8) ∈ spawnStatics tb := by simp [spawnStatics]
  have hm : Match env minS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans (rsp8 rfl).symm, rfl, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  refine (turn_walk0 hp h hs hpc a.turn wI1 (env := env) (Us := [(addrOf spawnMinLabel, 8)]) (Rs := []) rfl rfl
    (fun r _ h ↦ h) (fun b hb ↦ by
      rw [List.mem_singleton] at hb; subst hb; exact ⟨.inr hmem, show 0 < 8 by decide⟩) (List.pairwise_singleton _ _)
    nofun hm (by
      intro lf hlf
      simp only [List.mem_singleton] at hlf
      subst hlf; trivial) rfl wI1_ok (fun x hx ↦ ⟨hL x hx, name_le (hL x hx)⟩) a.words).mono
    fun st' ⟨lf, hlf, hh, hi1, hw1, hso⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨g1, g2, g3, g4⟩ := wI1_regs
  have hw8 : WordAt st'.data.dmem (addrOf spawnMinLabel) 8 (spawnDefaultStack + 1) := by
    have hx : (Sym.bin .add .W64 (.var 0) (.lit 1)).eval env = BitVec.ofNat 64 (spawnDefaultStack + 1) := by
      show BinOp.apply .add .W64 (reg st.data .r8) (BitVec.ofNat 64 1) = _
      rw [h8]
      decide
    have := wordAt_leaf hh.1 (r := 1) (o := 0) (n := 8) (w := 8) (x := spawnDefaultStack + 1) rfl (by decide) (by decide)
      (by decide) hx wI1_min
    rwa [BitVec.add_zero] at this
  exact ⟨hh.2.2, (hh.1.regs _ _ g1).trans (rsp8 rfl), hh.1.regs _ _ g2, hh.1.regs _ _ g3,
    ⟨hi1, vals_min hs hso a.vals (.inr hw8), hw1, (hh.1.regs _ _ g4).trans a.r13,
      fun q hq ↦ (a.turn.blk_std h hs hso (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hmem) hq).trans (a.text q hq)⟩, hw8⟩

/-- **The thread's id drawn**, to `Thread::new`'s call, or a stop. -/
theorem draw_id (hp : NativeRustcX64.Placed code k) {E : MachineState → Prop} (hx : IdExhaustedAt k E)
    (hSc : 16 ≤ Sc) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hL : ∀ x ∈ L, x.1 ∈ nameOs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 231))
    (hr : rspOf st.data = fb m + 8#64) (h14 : reg st.data .r14 = fb m + BitVec.ofNat 64 248)
    (hv : reg st.data .r8 = BitVec.ofNat 64 v) (hv64 : v < 2 ^ 64)
    (hmin : WordAt st.data.dmem (addrOf spawnMinLabel) 8 (spawnDefaultStack + 1))
    (a : NameAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R L D st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ E st' ∨
      AtNew k rt Sc σ c P tb off T m p wp i σ1 tbs Bs R L D v st') st := by
  have hmem : (addrOf threadIdCounterLabel, 8) ∈ spawnStatics tb := std_counter
  have hmap : Mapped st.data.dmem (addrOf threadIdCounterLabel) 8 := a.turn.std_map hs hmem
  let env : Env := Env.ofMachine st.data [(fb m, 744), (addrOf threadIdCounterLabel, 8)]
    (fun _ ↦ BitVec.ofNat 64 (wordOf st.data.dmem (addrOf threadIdCounterLabel) 8)) (Host.addrOf (k + 244)).toBitVec
  have hm : Match env counterS st.data := by
    have hb : Match env (init [744, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 0 248)] [(threadIdCounterLabel, 1)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans (rsp8 rfl).symm, h14, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    exact hb.withKnownBytes (known_word (wz ⟨hmap, rfl⟩) (by decide) rfl)
  refine Eventually.bind (turn_walk hp h hs hpc a.turn (a.vals.sized hmin) wI2 (env := env)
    (Us := [(addrOf threadIdCounterLabel, 8)]) (Rs := []) rfl rfl (fun r _ h ↦ h) (fun b hb ↦ by
      rw [List.mem_singleton] at hb; subst hb; exact ⟨.inr hmem, show 0 < 8 by decide⟩) (List.pairwise_singleton _ _)
    nofun (fun q hq hc ↦ counter_off hs hq (inBlks_single.mp hc)) hm (by
      intro lf hlf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> trivial) rfl wI2_ok (fun x hx ↦ ⟨hL x hx, name_le (hL x hx)⟩) a.words)
    fun st1 ⟨lf, hlf, hh, hi1, hv1, hw1, hso⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- the ids used up
    have hc : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (wordOf st.data.dmem (addrOf threadIdCounterLabel) 8)) (BitVec.ofNat 64 18446744073709551615) = true := hh.2.1.1
    rw [eq_apply, beq_iff_eq] at hc
    have hcv : wordOf st.data.dmem (addrOf threadIdCounterLabel) 8 = 18446744073709551615 := by
      have := congrArg BitVec.toNat hc
      rwa [toNat_ofNat_lt (lt_two64 (w := 8) (by decide) (wordOf_lt_pow _ _ _)), toNat_ofNat_lt (by decide)] at this
    have hcount : WordAt st1.data.dmem (addrOf threadIdCounterLabel) 8 18446744073709551615 := by
      have := word_kept hh.1 (r := 1) (o := 0) (n := 8) rfl (by decide) wI2_counter (wz ⟨hmap, hcv⟩)
      rwa [BitVec.add_zero] at this
    have hsp : rspOf st1.data = fb m + 8#64 := (hh.1.regs _ _ wI2_rsp).trans (rsp8 rfl)
    let e2 : Env := Env.ofMachine st1.data [(fb m, 744)] (fun _ ↦ 0) (Host.addrOf (k + 630)).toBitVec
    have hm2 : Match e2 frameS st1.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (rsp8 rfl).symm, trivial⟩ trivial trivial trivial
    refine Eventually.bind (turn_walk hp h hs hh.2.2 hi1 hv1 s628 (env := e2) (Us := []) (Rs := []) rfl rfl
      (fun r _ h ↦ h) nofun .nil nofun (fun _ _ ↦ not_inBlks_nil) hm2 (by
        intro lf hlf
        simp only [List.mem_singleton] at hlf
        subst hlf; rfl) (os := []) rfl s628_ok (L := []) nofun nofun) fun st2 ⟨lf, hlf, hh2, hi2, _, _, hso2⟩ ↦ ?_
    simp only [List.mem_singleton] at hlf
    subst hlf
    have h1 := h.rtp.1.1
    have h2 := h.rtp.1.2.1
    have hsp2 : rspOf st2.data = fb m := (hh2.1.regs _ _ s628_rsp).trans (ptr0_eval e2 0)
    have ht := fb_toNat h.rtp
    have hcount2 : WordAt st2.data.dmem (addrOf threadIdCounterLabel) 8 18446744073709551615 := hcount.of_agree fun j hj ↦ hso2 _ fun hc ↦
      hc.elim (fun hc ↦ (hs.stdOff _ ⟨_, hmem, inRange_ofNat hj (by omega)⟩).1 (.inl hc.1)) not_inBlks_nil
    refine (hx _ ⟨hh2.2.2.1, hh2.2.2.2, hcount2⟩ (by rw [hsp2, ht]; omega) (by rw [hsp2, ht]; omega)
      fun j hj ↦ (fun hq ↦ hi2.fr.off _ hq.2 hq.1) (stack_mine h.rtp ((sr_iff h.rtp).2 ?_))).mono fun _ h ↦ .inl h
    rw [hsp2, BitVec.toNat_add, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [ht]; omega), ht, BitVec.toNat_ofNat]
    omega
  · obtain ⟨g1, g2, g3, g4⟩ := wI2_regs
    refine .done _ (.inr ⟨hh.2.2.1, hh.2.2.2, (hh.1.regs _ _ g1).trans (ptr0_eval env 0),
      (hh.1.regs _ _ g2).trans (congrArg (fb m + ·) (show BitVec.ofInt 64 656 = BitVec.ofNat 64 656 by decide)), ?_,
      hh.1.regs _ _ g3, hi1, hv1, fun x hx ↦ ?_,
      fun q hq ↦ (a.turn.blk_std h hs hso (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hmem) hq).trans (a.text q hq)⟩)
    · refine (hh.1.regs _ _ g4).trans ((add_apply _ _).trans ?_)
      show reg st.data .r13 + BitVec.ofNat 64 1 = _
      rw [a.r13, ← BitVec.ofNat_add]
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact wordAt_leaf hh.1 (r := 0) (o := 168) (w := 8) (x := v) (v := .reg .r8) (n := 744) rfl (by decide)
          (by decide) hv64 hv wI2_size
      · exact hw1 x hx

end

#guard_axioms draw_id

end ProverAsm.Runtime.X64.PoolInit
