module

public import ProverAsm.Runtime.X64.PoolInit.TurnName
public import ProverAsm.Runtime.X64.PoolInit.TurnId
public import ProverAsm.Runtime.X64.PoolInit.TurnGetenv
public import ProverAsm.Runtime.X64.PoolInit.TurnPacket

/-!
# The new `Thread` and the spawn hooks (x86-64)

- `turn_call0`: a call that takes and gives no block, in a turn;
- `turn_new`: the call of `Thread::new` (`ThreadNewSpec`), which takes the name: the turn then holds the `Thread` at `t`
  and its name as a C string (`ThreadIs`), or the machine stopped;
- `to_packet_at`: from there to `339` (`AtPacket`): this thread's `SPAWN_HOOKS` holds no hook; its destructor is registered at
  the first use (`RegisterDtorSpec`, which needs `CxaThreadAtexitLinked`), and an empty list is dropped
  (`HooksDropSpec`).
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

@[expose] public section

/-- **The new `Thread`** at `t`: its two counts `1`, its name a C string, the block of `l ≥ 1` bytes at `s`. -/
structure ThreadIs (d : DataMem) (t s : BitVec 64) (l : Nat) : Prop where
  align : t.toNat % 8 = 0
  strong : WordAt d t 8 1
  weak : WordAt d (t + 8#64) 8 1
  name : WordAt d (t + 24#64) 8 s.toNat
  len : WordAt d (t + 32#64) 8 l
  name0 : s ≠ 0
  len1 : 1 ≤ l
  parker : WordAt d (t + 40#64) 4 0

end

public section

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 σ2 : RtState} {c P tb p wp q t : BitVec 64}
  {off T i cap n v : Nat} {tbs : Nat → BitVec 64} {m d d' : MachineData} {Bs N R : List Topo.Blk}
  {G : BitVec 64 → Prop}

omit [Host] in
/-- **A call that takes and gives no block**: the turn after it; its blocks, and the statics and the frame's words that the
call does not write, are as they were. -/
theorem turn_call0 [Kraken.Labels] (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) (hr : rspOf d = fb m)
    (he : Eff rt Sc σ1 σ2 G [] [] d d') (hG : ∀ q, G q → TurnW Sc tb m q) :
    (∃ R', TurnAt rt Sc σ c P tb off T m p wp i σ2 tbs Bs R' d') ∧
      (∀ q, InBlks Bs q → d'.dmem.get? q = d.dmem.get? q) ∧
      (∀ q, InRange (fb m) 744 q → ¬ G q → d'.dmem.get? q = d.dmem.get? q) ∧
      ∀ q, InStatics (spawnStatics tb) q → ¬ G q → d'.dmem.get? q = d.dmem.get? q := by
  have hi0 : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs ([] ++ Bs) R d := hi
  have hno : ∀ q, InBlks Bs q → ¬ InBlks [] q := fun _ _ ↦ not_inBlks_nil
  exact ⟨hi0.call h hs hr he hG hno, fun q hq ↦ hi0.blk_keep h hs hr he hG hno hq,
    fun q hq hg ↦ hi0.frame_keep h hr he hq hg, fun q hq hg ↦ hi0.std_keep h hs hr he hq hg⟩

/-- **The call of `Thread::new`** in a turn that holds the name. -/
theorem turn_new {E : MachineState → Prop} (hA : ∀ st, AllocStop st → E st) (hnew : ThreadNewSpec rt Sc)
    (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hconst : ReadOnly Sc σ c P tb m (tnConst, 16)) (halc : tnConst.toNat % 16 = 0) (hnc : n ≤ cap) (hn63 : n + 1 < 2 ^ 63)
    {D : BitVec 64 → Option UInt8} (hnz : ∀ j < n, D (q + BitVec.ofNat 64 j) ≠ some 0) {st : MachineState}
    (a : AtNew k rt Sc σ c P tb off T m p wp i σ1 tbs [(q, cap)] R (nameWords i cap q n) D v st) :
    Eventually (step1 Host.exe) (fun st' ↦ E st' ∨ (st'.pc = Host.addrOf (k + 244) ∧
      rspOf st'.data = fb m + 8#64 ∧ reg st'.data .r13 = BitVec.ofNat 64 (i + 1) ∧
      reg st'.data .r14 = fb m + BitVec.ofNat 64 248 ∧ FrameWords m st'.data [(168, v), (184, i)] ∧
      StdVals 1 tb st'.data.dmem ∧ ∃ σ2 R' s, ThreadIs st'.data.dmem (reg st'.data .rax) s (n + 1) ∧
        TurnAt rt Sc σ c P tb off T m p wp i σ2 tbs [(reg st'.data .rax, 48), (s, n + 1)] R' st'.data)) st := by
  have hi0 : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs ([(q, cap)] ++ []) R st.data := a.turn
  have hw : ∀ x ∈ nameWords i cap q n, WordAt st.data.dmem (fb m + BitVec.ofNat 64 x.1) 8 x.2 := fun x hx ↦
    a.words x (List.mem_cons_of_mem _ hx)
  have e8 : fb m + BitVec.ofNat 64 656 + 8#64 = fb m + BitVec.ofNat 64 664 := addr_add _ 656 8
  have e16 : fb m + BitVec.ofNat 64 656 + 16#64 = fb m + BitVec.ofNat 64 672 := addr_add _ 656 16
  have hro := a.turn.ro_bytes h a.rsp hconst
  refine (call_or_stop ((hnew σ1 q cap n).weaken hA) a.pc ⟨hi0.entry h hs a.rsp, ?_, ?_, ?_, hro.1, hro.2.1, halc, hn63, fun j hj ↦ by
      rw [a.text _ ⟨_, List.mem_singleton_self _, inRange_ofNat (Nat.lt_of_lt_of_le hj hnc) (by omega)⟩]; exact hnz j hj⟩).mono
    fun st' h' ↦ ?_
  · rw [a.rsi]
    exact (a.turn.frame_out h a.rsp (o := 656) (n := 24) (by decide) (by decide) (by decide)).1
  · intro j hj hc
    rw [a.rsi] at hc
    have hm := stack_mine h.rtp (fb_sr h.rtp (o := 656) (n := 24) (by decide) (by decide) (inRange_ofNat hj (by omega)))
    exact (a.turn.blk _ hc).1.1.elim hm.2 (not_isNone_of_isSome hm.1)
  · rw [a.rsi]
    refine ⟨hw (656, cap) (by simp [nameWords]), ?_, ?_, hnc⟩
    · rw [e8]; exact hw (664, q.toNat) (by simp [nameWords])
    · rw [e16]; exact hw (672, n) (by simp [nameWords])
  rcases h' with ⟨hpc', hr', σ2, s, he, h1, h2, h3, h4, h5, h6, h7⟩ | h'
  · have hG : ∀ q, NoG q → TurnW Sc tb m q := fun _ h ↦ h.elim
    obtain ⟨R', ht⟩ := hi0.call h hs a.rsp he hG fun _ hq ↦ absurd hq not_inBlks_nil
    rw [List.append_nil] at ht
    have hfk : ∀ q, InRange (fb m) 744 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      hi0.frame_keep h a.rsp he hq id
    refine .inr ⟨hpc'.trans a.ret, by rw [hr', a.rsp], (he.post.1.1 .r13 rfl).trans a.r13,
      (he.post.1.1 .r14 rfl).trans a.r14, FrameWords.keep (d := st.data) (fun x hx ↦ ?_) (by simp) hfk,
      a.vals.keep fun q hq ↦ hi0.std_keep h hs a.rsp he hq.std id, σ2, R', s,
      ⟨h1, h2, h3, h4, h5, h6, Nat.le_add_left 1 n, h7⟩, ht⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact a.words (168, v) (by simp)
    · exact hw (184, i) (by simp [nameWords])
  · exact .inl h'

/-- **At `SpawnHooks::drop`'s call.** -/
theorem hooks_dropped (hp : NativeRustcX64.Placed code k) (hdrop : HooksDropSpec rt Sc) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) {st : MachineState} (hpc : st.pc = Kraken.label! hooksDropLabel)
    (hret : retOf st.data = Host.addrOf (k + 270)) (hr : rspOf st.data = fb m)
    (hdi : reg st.data .rdi = fb m + BitVec.ofNat 64 248) (h13 : reg st.data .r13 = 0)
    (h14 : reg st.data .r14 = fb m + BitVec.ofNat 64 248) (h15 : reg st.data .r15 = t)
    (hw : FrameWords m st.data [(24, t.toNat), (168, v), (176, i + 1), (184, i)])
    (h0 : WordAt st.data.dmem (fb m + BitVec.ofNat 64 248) 8 0) (hv : StdVals 2 tb st.data.dmem)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs ((t, 48) :: N) R st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σ2 R',
        AtPacket k rt Sc σ c P tb off T m p wp i σ2 tbs t (reg st.data .rbp) v N R' st') ∧ StdVals 2 tb st'.data.dmem ∧
      ∀ q, InBlks ((t, 48) :: N) q → st'.data.dmem.get? q = st.data.dmem.get? q) st := by
  have hG : ∀ q, InRange (fb m + BitVec.ofNat 64 248) 8 q → TurnW Sc tb m q := fun q hq ↦
    frame_turnW h (by decide) (by decide) (by decide) hq
  have hi0 : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs ([] ++ (t, 48) :: N) R st.data := hi
  refine Eventually.bind (Spec.apply (hdrop σ1) hpc ⟨hi0.entry h hs hr, by
    rw [hdi]; exact hi.frame_out h hr (by decide) (by decide) (by decide), by rw [hdi]; exact h0⟩)
    fun st1 ⟨hpc1, hr1, he, h01⟩ ↦ ?_
  rw [hdi] at he h01
  obtain ⟨⟨R1, hi1⟩, hb1, hf1, hs1⟩ := turn_call0 h hs hi hr he hG
  have hv1 : StdVals 2 tb st1.data.dmem := hv.keep fun q hq ↦ hs1 q hq.std fun hc ↦
    frame_std h hs (by decide) (by decide) hc hq.std
  have hw1 : FrameWords m st1.data [(24, t.toNat), (168, v), (176, i + 1), (184, i)] := fun x hx ↦
    (hw x hx).of_agree fun j hj ↦ by
      have hx' : x.1 + 8 ≤ 248 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
      rw [addr_add]
      refine hf1 _ (inRange_ofNat (by omega) (by omega)) fun hc ↦ ?_
      have e1 := (fb_in h.rtp (o := 248) (n := 8) (by decide) (by decide)).1 hc
      have e2 := (fb_in h.rtp (o := x.1 + j) (n := 1) (q := fb m + BitVec.ofNat 64 (x.1 + j)) (by omega) (by omega)).1
        (by have := inRange_ofNat (a := fb m + BitVec.ofNat 64 (x.1 + j)) (n := 1) (i := 0) (by decide) (by decide)
            rwa [BitVec.add_zero] at this)
      omega
  let env : Env := Env.ofMachine st1.data [(fb m, 744)] (fun _ ↦ 0) 0
  have hsp1 : rspOf st1.data = fb m + 8#64 := by rw [hr1, hr]
  have hm : Match env droppedS st1.data := by
    have hb : Match env (init [744] [(.rsp, .ptr 0 8), (.r13, .lit 0), (.r14, .ptr 0 248)]) st1.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp1.trans (rsp8 rfl).symm, (he.post.1.1 .r13 rfl).trans h13,
        (he.post.1.1 .r14 rfl).trans h14, trivial⟩ trivial trivial trivial
    exact hb.withKnownBytes (known_word (x := 0) h01 (by decide) rfl)
  refine (turn_walk hp h hs (hpc1.trans hret) hi1 hv1 wH3 (env := env) (Us := []) (Rs := []) rfl rfl (fun r _ h ↦ h)
    nofun .nil nofun (fun _ _ ↦ not_inBlks_nil) hm (by
      intro lf hlf
      simp only [List.mem_singleton] at hlf
      subst hlf; trivial) rfl wH3_ok (by simp) hw1).mono fun st2 ⟨lf, hlf, hh, hi2, hv2, hw2, hso⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨g1, g2, g3, g4, g5⟩ := wH3_regs
  exact ⟨⟨σ1, R1, hh.2.2, (hh.1.regs _ _ g1).trans (rsp8 rfl), hh.1.regs _ _ g3,
      (hh.1.regs _ _ g4).trans ((he.post.1.1 .r15 rfl).trans h15), hh.1.regs _ _ g2,
      (hh.1.regs _ _ g5).trans (he.post.1.1 .rbp rfl), hw2, hi2⟩, hv2,
    fun q hq ↦ (hi1.blk_same h hs hso hq not_inBlks_nil).trans (hb1 q hq)⟩

omit [Host] in
/-- **The kept statics after a stretch that wrote this thread's `SPAWN_HOOKS`**, which holds no hook after it. -/
theorem vals_hooks [Kraken.Labels] (hs : SpawnReady Sc σ c P tb m)
    (hw : SameOutside d.dmem d'.dmem (WalkW Sc m [(spawnHooksCell tb, 16)])) (hv : StdVals 1 tb d.dmem)
    (h0 : WordAt d'.dmem (spawnHooksCell tb) 8 0) (hb : ∃ b ≤ 1, WordAt d'.dmem (spawnHooksCell tb + 8#64) 1 b)
    {ph : Nat} (hz : 2 ≤ ph → WordAt d'.dmem (spawnHooksCell tb + 8#64) 1 0) : StdVals ph tb d'.dmem := by
  have hn : ∀ r ∈ spawnStatics tb, NoWrap r.1 r.2 := fun r hr ↦ (hs.std r hr).2.1
  obtain ⟨⟨-, -, hmn, -⟩, ⟨-, hdl, -⟩, ⟨hlk, -⟩, -⟩ := std_apart hs.apart
  have hhn := hn (spawnHooksCell tb, 16) (by simp [spawnStatics])
  have keep : ∀ r ∈ spawnStatics tb, Apart (spawnHooksCell tb) 16 r.1 r.2 → ∀ q, InRange r.1 r.2 q →
      d'.dmem.get? q = d.dmem.get? q := fun r hr ha q hq ↦ hw q fun hc ↦ hc.elim
    (fun hc ↦ (hs.stdOff q ⟨r, hr, hq⟩).1 (.inl hc.1)) fun hc ↦ off_of_apart ha hhn (hn r hr) hq (inBlks_single.mp hc)
  obtain ⟨h1, -, ⟨f, h4, h5⟩, h6, h7, -⟩ := hv
  have hkm := keep (addrOf spawnMinLabel, 8) (by simp [spawnStatics]) (Or.symm hmn)
  exact ⟨word_blk0 (n := 12) (by decide) (by decide)
      (keep (addrOf envLockLabel, 12) (by simp [spawnStatics]) (Or.symm hlk)) h1, ⟨h0, hb⟩,
    ⟨f, word_blk0 (n := 8) (by decide) (by decide)
      (keep (addrOf minStackDlsymLabel, 8) (by simp [spawnStatics]) (Or.symm hdl)) h4, h5⟩,
    h6.imp (word_blk0 (n := 8) (by decide) (by decide) hkm) (word_blk0 (n := 8) (by decide) (by decide) hkm),
    fun _ ↦ word_blk0 (n := 8) (by decide) (by decide) hkm (h7 (by decide)), hz⟩

/-- **From `Thread::new`'s return to `339`.** -/
theorem to_packet_at (hp : NativeRustcX64.Placed code k) (hreg : RegisterDtorSpec rt Sc) (hdrop : HooksDropSpec rt Sc)
    {E : MachineState → Prop} (hE : DtorsIn E) (hcxa : CxaThreadAtexitLinked) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) (hi1' : i + 1 < 2 ^ 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 244)) (hr : rspOf st.data = fb m + 8#64)
    (hax : reg st.data .rax = t) (h13 : reg st.data .r13 = BitVec.ofNat 64 (i + 1))
    (h14 : reg st.data .r14 = fb m + BitVec.ofNat 64 248) (hw : FrameWords m st.data [(168, v), (184, i)])
    (hv : StdVals 1 tb st.data.dmem) (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs ((t, 48) :: N) R st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ E st' ∨ (∃ σ2 R',
        AtPacket k rt Sc σ c P tb off T m p wp i σ2 tbs t (reg st.data .rbp) v N R' st') ∧ StdVals 2 tb st'.data.dmem ∧
      ∀ q, InBlks ((t, 48) :: N) q → st'.data.dmem.get? q = st.data.dmem.get? q) st := by
  have hcm : (spawnHooksCell tb, 16) ∈ spawnStatics tb := by simp [spawnStatics]
  have hU : ∀ b ∈ [(spawnHooksCell tb, 16)], (b ∈ (t, 48) :: N ∨ b ∈ spawnStatics tb) ∧ 0 < b.2 := fun b hb ↦ by
    rw [List.mem_singleton] at hb; subst hb; exact ⟨.inr hcm, show 0 < 16 by decide⟩
  -- a block of the turn's is off the static
  have hoff : ∀ {σ' : RtState} {R' : List Topo.Blk} {d : MachineData},
      TurnAt rt Sc σ c P tb off T m p wp i σ' tbs ((t, 48) :: N) R' d → ∀ q, InBlks ((t, 48) :: N) q →
        ¬ InBlks [(spawnHooksCell tb, 16)] q := fun ht q hq hc ↦
    (new_off h hs (ht.blk q hq).1.1).2.2 ⟨_, hcm, inBlks_single.mp hc⟩
  have hbyte : ∀ {d : DataMem} {x : Nat}, WordAt d (spawnHooksCell tb + BitVec.ofNat 64 8) 1 x →
      WordAt d (spawnHooksCell tb + 8#64) 1 x := fun h ↦ h
  -- the walk from `Thread::new`'s return, for the state byte `b`
  let envA : Nat → Env := fun j ↦ Env.ofMachine st.data [(fb m, 744), (spawnHooksCell tb, 16)] (fun _ ↦ 0)
    (Host.addrOf (k + j)).toBitVec
  have start : ∀ {b j : Nat}, WordAt st.data.dmem (spawnHooksCell tb + 8#64) 1 b → Match (envA j) (hookS b) st.data :=
    fun {b j} hb ↦ by
      have hm0 : Match (envA j) (init [744, 16] [(.rsp, .ptr 0 8), (.r14, .ptr 0 248)]) st.data :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans (rsp8 rfl).symm, h14, trivial⟩ trivial trivial trivial
      refine ((hm0.withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_
      · exact known_word (x := (spawnHooksCell tb).toNat) hi.w160 (by decide)
          ((ptr0_eval (envA j) 1).trans (ofNat_toNat64 _).symm)
      · exact known_word (x := 0) (wz hv.hooks.1) (by decide) rfl
      · exact known_word (x := b) hb (by decide) rfl
  have hL : ∀ x ∈ [(168, v), (184, i)], x.1 ∈ [168, 184] ∧ x.1 + 8 ≤ 744 := by simp
  obtain ⟨b, hb1, hb⟩ := hv.hooks.2
  rcases Nat.lt_or_ge b 1 with hb0 | hb0
  · -- registered before
    obtain rfl : b = 0 := by omega
    refine Eventually.bind (turn_walk0 hp h hs hpc hi wH0 (env := envA 270) (Us := [(spawnHooksCell tb, 16)])
      (Rs := []) rfl rfl (fun r _ h ↦ h) hU (List.pairwise_singleton _ _) nofun (start hb) (by
        intro lf hlf
        simp only [List.mem_singleton] at hlf
        subst hlf; rfl) rfl wH0_ok hL hw) fun st1 ⟨lf, hlf, hh, hi1, hw1, hso⟩ ↦ ?_
    simp only [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := wH0_regs
    have hm1 : Match (envA 270) wH0.S0 st1.data := hh.1
    have k0 : WordAt st1.data.dmem (spawnHooksCell tb) 8 0 := by
      have := wordAt_leaf hm1 (r := 1) (o := 0) (w := 8) (x := 0) (v := .lit 0) (n := 16) rfl (by decide) (by decide)
        (by decide) rfl wH0_hook.1
      rwa [BitVec.add_zero] at this
    have k1 := word_kept hm1 (r := 1) (o := 8) (w := 1) (n := 16) rfl (by decide) wH0_hook.2 hb
    have hv1 := vals_hooks (ph := 2) hs hso hv k0 ⟨0, by decide, hbyte k1⟩ fun _ ↦ hbyte k1
    refine (hooks_dropped hp hdrop h hs hh.2.2.1 hh.2.2.2 ((hm1.regs _ _ g1).trans (ptr0_eval _ 0)) (hm1.regs _ _ g2)
      (hm1.regs _ _ g3) (hm1.regs _ _ g4) ((hm1.regs _ _ g5).trans hax) (v := v) (fun x hx ↦ ?_) ?_ hv1 hi1).mono
      fun st2 ⟨⟨σ2, R2, h2⟩, h3, h4⟩ ↦ .inr ⟨⟨σ2, R2, ?_⟩, h3, fun q hq ↦
        (h4 q hq).trans (hi.blk_same h hs hso hq (hoff hi q hq))⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact wordAt_leaf hm1 (r := 0) (o := 24) (n := 744) (v := .reg .rax) rfl (by decide) (by decide) t.isLt
          (hax.trans (ofNat_toNat64 t).symm) (wH0_words (24, .reg .rax) (by simp))
      · exact hw1 (168, v) (by simp)
      · exact wordAt_leaf hm1 (r := 0) (o := 176) (n := 744) (v := .reg .r13) rfl (by decide) (by decide) hi1' h13
          (wH0_words (176, .reg .r13) (by simp))
      · exact hw1 (184, i) (by simp)
    · exact wordAt_leaf hm1 (r := 0) (o := 248) (n := 744) (v := .lit 0) rfl (by decide) (by decide) (by decide) rfl
        (wH0_words (248, .lit 0) (by simp))
    · rw [show reg st1.data .rbp = reg st.data .rbp from hm1.regs _ _ g6] at h2; exact h2
  · -- the first use: the destructor is registered
    obtain rfl : b = 1 := by omega
    refine Eventually.bind (turn_walk0 hp h hs hpc hi wH1 (env := envA 610) (Us := [(spawnHooksCell tb, 16)])
      (Rs := []) rfl rfl (fun r _ h ↦ h) hU (List.pairwise_singleton _ _) nofun (start hb) (by
        intro lf hlf
        simp only [List.mem_singleton] at hlf
        subst hlf; rfl) rfl wH1_ok hL hw) fun st1 ⟨lf, hlf, hh, hi1, hw1, hso⟩ ↦ ?_
    simp only [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := wH1_regs
    have hm1 : Match (envA 610) wH1.S0 st1.data := hh.1
    have hr1 : rspOf st1.data = fb m := (hm1.regs _ _ g1).trans (ptr0_eval _ 0)
    have k0 : WordAt st1.data.dmem (spawnHooksCell tb) 8 0 := by
      have := word_kept hm1 (r := 1) (o := 0) (w := 8) (n := 16) rfl (by decide) wH1_hook.1 (wz hv.hooks.1)
      rwa [BitVec.add_zero] at this
    have k1 := word_kept hm1 (r := 1) (o := 8) (w := 1) (n := 16) rfl (by decide) wH1_hook.2 hb
    have hv1 := vals_hooks (ph := 1) hs hso hv k0 ⟨1, by decide, hbyte k1⟩ fun h ↦ absurd h (by decide)
    have w24 : WordAt st1.data.dmem (fb m + BitVec.ofNat 64 24) 8 t.toNat :=
      wordAt_leaf hm1 (r := 0) (o := 24) (n := 744) (v := .reg .rax) rfl (by decide) (by decide) t.isLt
        (hax.trans (ofNat_toNat64 t).symm) wH1_word
    have hi10 : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs ([] ++ (t, 48) :: N) R st1.data := hi1
    have hrun := hreg E hE σ1 st1.data ⟨hi10.entry h hs hr1, hcxa⟩
    rw [show (⟨st1.data, Kraken.label! ProverX64V3Clmul.Runtime.Register.entryLabel⟩ : MachineState) = st1 from
      congrArg (fun p ↦ (⟨st1.data, p⟩ : MachineState)) hh.2.2.1.symm] at hrun
    refine Eventually.bind hrun
      fun st2 h2 ↦ ?_
    rcases h2 with ⟨hpc2, hr2, σ2, he, _⟩ | h2
    swap
    · exact .done _ (.inl h2)
    obtain ⟨⟨R2, hi2⟩, hb2, hf2, hs2⟩ := turn_call0 h hs hi1 hr1 he fun _ h ↦ h.elim
    have hv2 : StdVals 1 tb st2.data.dmem := hv1.keep fun q hq ↦ hs2 q hq.std id
    have hw2 : FrameWords m st2.data [(24, t.toNat), (168, v), (184, i)] := by
      refine FrameWords.keep (d := st1.data) (fun x hx ↦ ?_) (by simp) fun q hq ↦ hf2 q hq id
      rcases List.mem_cons.1 hx with rfl | hx
      · exact w24
      · exact hw1 x hx
    let env2 : Env := Env.ofMachine st2.data [(fb m, 744), (spawnHooksCell tb, 16)] (fun _ ↦ 0)
      (Host.addrOf (k + 270)).toBitVec
    have hm2 : Match env2 regdS st2.data := by
      have hb : Match env2 (init [744, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 0 248)]) st2.data :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(hr2.trans (congrArg (· + 8#64) hr1)).trans (rsp8 rfl).symm,
          (he.post.1.1 .rbx rfl).trans (hm1.regs _ _ g2), (he.post.1.1 .r14 rfl).trans (hm1.regs _ _ g4), trivial⟩
          trivial trivial trivial
      exact hb.withKnownBytes (known_word (x := 0) (wz hv2.hooks.1) (by decide) rfl)
    refine Eventually.bind (turn_walk0 hp h hs (hpc2.trans hh.2.2.2) hi2 wH2 (env := env2)
      (Us := [(spawnHooksCell tb, 16)]) (Rs := []) rfl rfl (fun r _ h ↦ h) hU (List.pairwise_singleton _ _) nofun hm2 (by
        intro lf hlf
        simp only [List.mem_singleton] at hlf
        subst hlf; rfl) rfl wH2_ok (by simp) hw2) fun st3 ⟨lf, hlf, hh3, hi3, hw3, hso3⟩ ↦ ?_
    simp only [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := wH2_regs
    have hm3 : Match env2 wH2.S0 st3.data := hh3.1
    have j0 : WordAt st3.data.dmem (spawnHooksCell tb) 8 0 := by
      have := wordAt_leaf hm3 (r := 1) (o := 0) (w := 8) (x := 0) (v := .lit 0) (n := 16) rfl (by decide) (by decide)
        (by decide) rfl wH2_hook.1
      rwa [BitVec.add_zero] at this
    have j1 := wordAt_leaf hm3 (r := 1) (o := 8) (w := 1) (x := 0) (v := .lit 0) (n := 16) rfl (by decide) (by decide)
      (by decide) rfl wH2_hook.2
    have hv3 := vals_hooks (ph := 2) hs hso3 hv2 j0 ⟨0, by decide, hbyte j1⟩ fun _ ↦ hbyte j1
    refine (hooks_dropped hp hdrop h hs hh3.2.2.1 hh3.2.2.2 ((hm3.regs _ _ f1).trans (ptr0_eval _ 0))
      (hm3.regs _ _ f2) (hm3.regs _ _ f3) (hm3.regs _ _ f4) ((hm3.regs _ _ f5).trans ((he.post.1.1 .r15 rfl).trans
        ((hm1.regs _ _ g5).trans hax))) (v := v) (fun x hx ↦ ?_) ?_ hv3 hi3).mono
      fun st4 ⟨⟨σ4, R4, h2⟩, h3, h4⟩ ↦ .inr ⟨⟨σ4, R4, ?_⟩, h3, fun q hq ↦ (h4 q hq).trans
        ((hi2.blk_same h hs hso3 hq (hoff hi2 q hq)).trans ((hb2 q hq).trans
          (hi.blk_same h hs hso hq (hoff hi q hq))))⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hw3 (24, t.toNat) (by simp)
      · exact hw3 (168, v) (by simp)
      · exact wordAt_leaf hm3 (r := 0) (o := 176) (n := 744) (v := .reg .r13) rfl (by decide) (by decide) hi1'
          ((he.post.1.1 .r13 rfl).trans ((hm1.regs _ _ g3).trans h13)) (wH2_words (176, .reg .r13) (by simp))
      · exact hw3 (184, i) (by simp)
    · exact wordAt_leaf hm3 (r := 0) (o := 248) (n := 744) (v := .lit 0) rfl (by decide) (by decide) (by decide) rfl
        (wH2_words (248, .lit 0) (by simp))
    · rw [show reg st3.data .rbp = reg st.data .rbp from
        (hm3.regs _ _ f6).trans ((he.post.1.1 .rbp rfl).trans (hm1.regs _ _ g6))] at h2
      exact h2

end

#guard_axioms turn_new
#guard_axioms to_packet_at

end ProverAsm.Runtime.X64.PoolInit
