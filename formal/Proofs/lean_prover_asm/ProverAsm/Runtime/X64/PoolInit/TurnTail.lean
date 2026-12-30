module

public import ProverAsm.Runtime.X64.PoolInit.TurnTailWalks
public import ProverAsm.Runtime.X64.PoolInit.TurnAttr

/-!
# The end of a turn, and the turn (x86-64)

- `CountAt`: a count in memory the run got that the pool does not use; `TailAt`: the turn after the creation, the new
  thread among the started ones, the creator still holding one reference to its `Thread` and one to the packet;
- `finish_turn`: from `pthread_create`'s return with a thread to the loop's test: the attributes destroyed, the thread
  detached, the two references dropped, neither the last;
- `spawn_turn`: **one turn of the spawn loop** (`SpawnTurnOr`), from `TurnHyps`.

Hypotheses of its own (`TailHyps`): `CreateCall`, `pthread_create`'s call, which `create_at` (`TurnCreate.lean`) proves from its
contract and the worker's start; `CreateFailsBy`, the path that prints an error and aborts where this run's
`pthread_create` returned an error. `CreateFails`: the same without that fact.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.Pool.ParallelPoolClosure02
open ProverX64V3Clmul.DispKit (RunsBy eventually_runsBy)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome scratch_iff)

@[expose] public section

/-- **The count `v` at `t`**: eight bytes that the run got, none of the runtime's, none the pool
uses and none of a thread's own. -/
structure CountAt [Kraken.Labels] (σ : RtState) (m : MachineData) (σ1 : RtState) (d : DataMem) (p wp : BitVec 64) (T i : Nat)
    (tbs : Nat → BitVec 64) (off : Nat) (t : BitVec 64) (v : Nat) : Prop where
  nw : NoWrap t 8
  word : WordAt d t 8 v
  new : ∀ q, InRange t 8 q → NewAt σ m σ1 d q ∧ ¬ PoolUses p wp T i tbs off d q ∧ OffThreads tbs off i q

/-- **A turn after its creation**, the threads `1` to `i - 1` started: the count `nt` of the new `Thread` at `t`
and that of the packet at `pk`, the creator holding one reference to each. -/
structure TailAt [Kraken.Labels] (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat)
    (m : MachineData) (p wp : BitVec 64) (i : Nat) (tbs : Nat → BitVec 64) (t pk : BitVec 64) (nt : Nat) (σ1 : RtState)
    (R : List Topo.Blk) (d : MachineData) : Prop where
  turn : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs [] R d
  vals : StdVals 2 tb d.dmem
  words : FrameWords m d [(24, t.toNat)]
  thread : CountAt σ m σ1 d.dmem p wp T i tbs off t nt
  packet : CountAt σ m σ1 d.dmem p wp T i tbs off pk 2
  apart : Apart t 8 pk 8
  r13 : reg d .r13 = BitVec.ofNat 64 i
  rbx : reg d .rbx = pk

section Hyps

variable [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat) (m : MachineData)
  (p wp : BitVec 64) (A : Attrs) (E : MachineState → Prop)

/-- **`pthread_create`'s call** (`create_at` proves it): it returns to `491` with the attributes
as they were, and either a thread more, its joinable handle at `32` of the frame, or an error number and the turn as it was. -/
def CreateCall : Prop :=
  ∀ i tbs t s f pk nm e l n σ1 R st, 1 ≤ i → i < T →
    AtCreate k rt Sc σ c P tb off T m p wp i tbs A t s f pk nm e l spawnDefaultStack n σ1 R st →
    Eventually (step1 Host.exe) (fun st' ↦ E st' ∨ (st'.pc = Host.addrOf (k + 491) ∧
      rspOf st'.data = fb m + 8#64 ∧ reg st'.data .r15 = fb m + BitVec.ofNat 64 248 ∧
      A.Init st'.data.dmem (fb m + BitVec.ofNat 64 248) ∧
      (((reg st'.data .rax).setWidth 32 = 0#32 ∧
          ∃ nt ≥ 2, ∃ σ2 R' tbs', TailAt rt Sc σ c P tb off T m p wp (i + 1) tbs' t pk nt σ2 R' st'.data ∧
            ∃ x : BitVec 64, WordAt st'.data.dmem (fb m + BitVec.ofNat 64 32) 8 x.toNat ∧ A.Joinable σ2 st'.data.dmem x) ∨
        ((reg st'.data .rax).setWidth 32 ≠ 0#32 ∧ ∃ σ2 R',
          AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l spawnDefaultStack (BitVec.ofNat 64 (i + 1)) σ2 R' st'.data ∧
            StdVals 2 tb st'.data.dmem)))) st

/-- **No thread was made** (open; a refused thread's named end): from directive `675` the code drops the start block, destroys the attributes, drops
the rest, prints the error and aborts. -/
def CreateFails : Prop :=
  ∀ i tbs t s f pk nm e l v x σ1 R st, st.pc = Host.addrOf (k + 675) → rspOf st.data = fb m + 8#64 →
    AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R st.data → StdVals 2 tb st.data.dmem →
    A.Init st.data.dmem (fb m + BitVec.ofNat 64 248) → Eventually (step1 Host.exe) E st

/-- `CreateFails` from the states that have `Q`. -/
def CreateFailsIf (Q : MachineState → Prop) : Prop :=
  ∀ i tbs t s f pk nm e l v x σ1 R st, st.pc = Host.addrOf (k + 675) → rspOf st.data = fb m + 8#64 →
    AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R st.data → StdVals 2 tb st.data.dmem →
    A.Init st.data.dmem (fb m + BitVec.ofNat 64 248) → Q st → Eventually (step1 Host.exe) E st

/-- **`CreateFails` where the call that refused is known**: the run made the call of `pthread_create` that returns to `491`, and it returned an error. -/
def CreateFailsBy : Prop := CreateFailsIf k rt Sc σ c P tb off T m p wp A E (CallRefused E "pthread_create" (Host.addrOf (k + 491)))

/-- **What the end of a turn takes.** -/
structure TailHyps : Prop where
  create : CreateCall k rt Sc σ c P tb off T m p wp A E
  fails : CreateFailsBy k rt Sc σ c P tb off T m p wp A E
  slots : ∀ l ∈ ["pthread_attr_destroy", "pthread_detach"], SlotRead Sc σ c P tb m l

/-- **What a turn takes**, at every entry of the closure: its three parts' hypotheses. -/
def TurnHyps (rt : Runtime) (Sc off k : Nat) (tb : BitVec 64) (A : Attrs) (E : MachineState → Prop) : Prop :=
  ∀ σ c P T m p wp, ClosurePre rt Sc σ c P T m → SpawnReady Sc σ c P tb m →
    FirstHalf k rt Sc σ c P tb off T m p wp E ∧ AttrHyps k rt Sc σ c P tb off T m p wp A E ∧
      TailHyps k rt Sc σ c P tb off T m p wp A E

end Hyps

end

public section

section Turn

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 σ2 : RtState} {c P tb p wp t pk : BitVec 64}
  {off T i v nt : Nat} {tbs : Nat → BitVec 64} {m d d' : MachineData} {Bs R Us : List Topo.Blk} {G : BitVec 64 → Prop}
  {A : Attrs} {E : MachineState → Prop}

omit [Host] in
/-- **A count stays** where the bytes that the run got stay. -/
theorem CountAt.keep [Kraken.Labels] (h : CountAt σ m σ1 d.dmem p wp T i tbs off t v)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d)
    (he : ∀ q, NewAt σ m σ1 d.dmem q → d'.dmem.get? q = d.dmem.get? q ∧ ¬ σ2.own q) :
    CountAt σ m σ2 d'.dmem p wp T i tbs off t v := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, word_blk0 (n := 8) (by decide) (by decide) (fun q hq ↦ (he q (h3 q hq).1).1) h2, fun q hq ↦ ?_⟩
  obtain ⟨hn, hu, ho⟩ := h3 q hq
  exact ⟨⟨hn.1, (he q hn).2, by rw [(he q hn).1]; exact hn.2.2⟩, fun hc ↦ hu (hc.imp_left
    (poolBytes_congr hi.made.wNw fun q hq ↦ (he q (hi.made.wNew q hq)).1)), ho⟩

omit [Host] in
/-- The bytes the run got, across a walk that writes the frame only. -/
theorem got_walk [Kraken.Labels] (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hw : SameOutside d.dmem d'.dmem (WalkW Sc m [])) {q : BitVec 64} (hn : NewAt σ m σ1 d.dmem q) :
    d'.dmem.get? q = d.dmem.get? q ∧ ¬ σ1.own q :=
  ⟨hw q fun hc ↦ hc.elim (fun hc ↦ (new_off h hs hn.1).1 ((sr_iff h.rtp).2 (by have := (s_iff h.rtp).1 hc.1; omega)))
    not_inBlks_nil, hn.2.1⟩

omit [Host] in
/-- The bytes the run got, across a call that takes no block. -/
theorem got_call [Kraken.Labels] (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hr : rspOf d = fb m) (he : Eff rt Sc σ1 σ2 G [] [] d d') (hG : ∀ q, G q → TurnW Sc tb m q) {q : BitVec 64}
    (hn : NewAt σ m σ1 d.dmem q) : d'.dmem.get? q = d.dmem.get? q ∧ ¬ σ2.own q := by
  have h1 := h.rtp.1.1
  refine ⟨Eff.keep he hn.2.2 hn.2.1 (fun hc ↦ ?_) (fun hg ↦ ?_) not_inBlks_nil, fun ho ↦ ?_⟩
  · rw [scratch_iff (by rw [hr, fb_toNat h.rtp]; omega), hr, fb_toNat h.rtp] at hc
    exact (new_off h hs hn.1).1 ((sr_iff h.rtp).2 (by omega))
  · obtain ⟨-, h4, h5⟩ := turnW_mine h hs (hG q hg)
    exact hn.1.elim h5 (not_isNone_of_isSome h4)
  · rcases he.own q ho with ho | ho | ho
    · exact hn.2.1 ho
    · exact not_isNone_of_isSome hn.2.2 ho
    · exact not_inBlks_nil ho

omit [Host] in
/-- **The runtime's own bytes across a walk** that writes the frame only: a joinable handle stays one. -/
theorem join_walk [Kraken.Labels] (h : ClosurePre rt Sc σ c P T m) (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d)
    (hw : SameOutside d.dmem d'.dmem (WalkW Sc m [])) {x : BitVec 64} (hJ : A.Joinable σ1 d.dmem x) :
    A.Joinable σ1 d'.dmem x :=
  A.join_frame _ _ _ _ hJ fun q hq ↦ hw q fun hc ↦ hc.elim (fun hc ↦ by
    have hm := stack_mine (q := q) h.rtp ((sr_iff h.rtp).2 (by have := (s_iff h.rtp).1 hc.1; omega))
    exact frame_own hi.fr hm.1 hm.2 hq) not_inBlks_nil

/-- **A call at the end of the turn**, which writes at most the attributes. -/
theorem TailAt.call (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : TailAt rt Sc σ c P tb off T m p wp i tbs t pk nt σ1 R d) (hr : rspOf d = fb m)
    (ho : LibRet rt Sc σ1 σ2 G d d') (hG : ∀ q, G q → InRange (fb m + BitVec.ofNat 64 248) attrBytes q) :
    (∃ R', TailAt rt Sc σ c P tb off T m p wp i tbs t pk nt σ2 R' d') ∧ (∀ r, calleeSaved r = true → reg d' r = reg d r) ∧
      ∀ q, InRange (fb m) 744 q → ¬ G q → d'.dmem.get? q = d.dmem.get? q := by
  have he := lib_effect ho
  have hGW : ∀ q, G q → TurnW Sc tb m q := fun q hq ↦ attr_turnW h (hG q hq)
  obtain ⟨⟨R', hi'⟩, -, hf, hst⟩ := turn_call0 h hs a.turn hr he hGW
  have hsv : ∀ r, calleeSaved r = true → reg d' r = reg d r := he.post.1.1
  have hn := fun q (hq : NewAt σ m σ1 d.dmem q) ↦ got_call h hs hr he hGW hq
  refine ⟨⟨R', ⟨hi', a.vals.keep fun q hq ↦ hst q hq.std fun hc ↦
      frame_std h hs (o := 248) (n := 56) (by decide) (by decide) (hG q hc) hq.std, fun y hy ↦ ?_,
    a.thread.keep a.turn hn, a.packet.keep a.turn hn, a.apart, (hsv .r13 rfl).trans a.r13, (hsv .rbx rfl).trans a.rbx⟩⟩, hsv, hf⟩
  rw [List.mem_singleton] at hy
  subst hy
  have hy0 : WordAt d.dmem (fb m + BitVec.ofNat 64 24) 8 t.toNat := a.words (24, t.toNat) (by simp)
  show WordAt d'.dmem (fb m + BitVec.ofNat 64 24) 8 t.toNat
  refine hy0.of_agree fun j hj ↦ ?_
  have hq : InRange (fb m + BitVec.ofNat 64 24) 8 (fb m + BitVec.ofNat 64 24 + BitVec.ofNat 64 j) :=
    inRange_ofNat hj (by omega)
  refine hf _ (by rw [addr_add]; exact inRange_ofNat (show 24 + j < 744 by omega) (by omega)) fun hc ↦ ?_
  have e1 := (fb_in h.rtp (o := 248) (n := 56) (by decide) (by decide)).1 (hG _ hc)
  have e2 := (fb_in h.rtp (o := 24) (n := 8) (by decide) (by decide)).1 hq
  omega

/-- **The turn's own instructions, writing memory the run got** that the pool does not use, besides what a turn writes. -/
theorem TurnAt.step_new {W : BitVec 64 → Prop} (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs [] R d) (hk : Kept d.dmem d'.dmem)
    (hw : SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → TurnW Sc tb m q ∨ (NewAt σ m σ1 d.dmem q ∧ ¬ PoolUses p wp T i tbs off d.dmem q ∧
      OffThreads tbs off i q))
    (hh : HoleKept d d') (hdf : d'.df = false) : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs [] R d' := by
  have hf : Fr rt σ σ1 (VT Sc σ c P tb m) m d' := by
    refine frame_step hi.fr hk hw (fun q hq ↦ ?_) fun l hl j hj hq ↦ ?_
    · rcases hW q hq with h3 | h3
      · obtain ⟨h4, h5, h6⟩ := turnW_mine h hs h3
        exact ⟨h4, frame_own hi.fr h5 h6⟩
      · exact ⟨.inl (.inr (.inr h3.1.1)), h3.1.2.1⟩
    · have hg := got_mine h.rtp hl (inRange_ofNat hj (by omega))
      rcases hW _ hq with (⟨h3, -⟩ | h3) | h3
      · exact hg.2.2 ((sr_iff h.rtp).2 (by have := (s_iff h.rtp).1 h3; omega))
      · obtain ⟨r, hr, hin⟩ := h3
        exact (hs.std r hr).2.2 l hl j hj hin
      · exact h3.1.1.elim hg.2.1 (not_isNone_of_isSome hg.1)
  refine hi.change hdf hf hh (fun q hq ↦ hw q fun hq' ↦ ?_) (fun q hq ↦ ?_) ⟨rfl, rfl⟩
    (hi.threads.write_off fun j h0 hj q hq ↦ hw q fun hq' ↦ ?_) hi.live (fun _ h ↦ h) fun q hq ↦ absurd hq not_inBlks_nil
  · obtain ⟨-, h1, h2⟩ := keep_mine h hq
    rcases hW q hq' with (⟨-, h3⟩ | h3) | h3
    · obtain ⟨o, ho, hq⟩ := hq
      exact h3 o ho hq
    · obtain ⟨o, ho, hq⟩ := hq
      have hb := keepOffs_le o ho
      exact (hs.stdOff q h3).2 (fb_sr h.rtp (by omega) (by omega) hq)
    · exact h3.1.1.elim h2 (not_isNone_of_isSome h1)
  · have hn := hi.made.uses hq
    refine ⟨hw q fun hq' ↦ ?_, hn.2.1⟩
    rcases hW q hq' with h3 | h3
    · obtain ⟨-, h4, h5⟩ := turnW_mine h hs h3
      exact hn.1.elim h5 (not_isNone_of_isSome h4)
    · exact h3.2.1 hq
  · rcases hW q hq' with h3 | h3
    · obtain ⟨-, h4, h5⟩ := turnW_mine h hs h3
      exact (hi.threads.mine j h0 hj q hq).1.elim h5 (not_isNone_of_isSome h4)
    · rw [hi.tls] at hq
      exact h3.2.2 j h0 hj hq

omit [Host] in
/-- A count other than `1`, with one reference dropped, is not `0`. -/
theorem drop_test {x : BitVec 64} (hx : x ≠ 1#64) : (!CmpOp.apply .eq .W64
    (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = true := by
  have e : BinOp.apply .sub .W64 x (BitVec.ofNat 64 1) = x - 1#64 := by simp only [BinOp.apply, low_W64, ext_W64]
  rw [e, eq_apply, Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  refine hx ?_
  rw [← BitVec.sub_add_cancel x 1#64, h]
  rfl

omit [Host] in
/-- The two counts are bytes the run got that the pool does not use. -/
theorem TailAt.counts [Kraken.Labels] (a : TailAt rt Sc σ c P tb off T m p wp i tbs t pk nt σ1 R d) :
    ∀ b ∈ [(t, 8), (pk, 8)], 0 < b.2 ∧ NoWrap b.1 b.2 ∧ ∀ q, InRange b.1 b.2 q →
      NewAt σ m σ1 d.dmem q ∧ ¬ PoolUses p wp T i tbs off d.dmem q ∧ OffThreads tbs off i q := fun b hb ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨show 0 < 8 by decide, a.thread.nw, a.thread.new⟩
  · exact ⟨show 0 < 8 by decide, a.packet.nw, a.packet.new⟩

omit [Host] in
/-- **The frame and the two counts are a walk's regions.** -/
theorem TailAt.wfs [Kraken.Labels] (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : TailAt rt Sc σ c P tb off T m p wp i tbs t pk nt σ1 R d) {env : Env}
    (he : env.regions = [(fb m, 744), (t, 8), (pk, 8)]) (hd : env.mem0 = d.dmem) : env.WFRo := by
  have hU := a.counts
  refine wfro_split (W := [(fb m, 744), (t, 8), (pk, 8)]) (R := []) (by rw [he, List.append_nil]) (fun r _ h ↦ h)
    (fun x hx ↦ ?_) ?_ nofun
  · rw [List.append_nil] at hx
    rw [hd]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨fb_noWrap h.rtp, fb_mapped h.rtp a.turn.fr.off⟩
    · have hb := (hU x hx).2
      have hw : x.1.toNat + x.2 ≤ 2 ^ 64 := hb.1
      exact ⟨hb.1, fun j hj ↦ (hb.2 _ (inRange_ofNat hj (by omega))).1.2.2⟩
  · refine List.pairwise_cons.2 ⟨fun b hb ↦ ?_, List.pairwise_cons.2 ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩⟩
    · exact apart_of_inRange (show 0 < 744 by decide) (hU b hb).1 (fb_noWrap h.rtp) (hU b hb).2.1 fun q hq hq' ↦
        (new_off h hs ((hU b hb).2.2 q hq').1.1).1 (fb_sr0 h.rtp hq)
    · rw [List.mem_singleton] at hb
      subst hb
      exact a.apart

/-- The state at `503`, as the executor states it. -/
theorem TailAt.at503 {st : MachineState} (a : TailAt rt Sc σ c P tb off T m p wp i tbs t pk nt σ1 R st.data)
    (hr : rspOf st.data = fb m + 8#64) {x y ret : BitVec 64} (hx : x = BitVec.ofNat 64 nt) (hy : y = BitVec.ofNat 64 2) :
    Match (Env.ofMachine st.data [(fb m, 744), (t, 8), (pk, 8)] (fun j ↦ if j = 0 then x else y) ret) c3S st.data := by
  have hm0 : Match (Env.ofMachine st.data [(fb m, 744), (t, 8), (pk, 8)] (fun j ↦ if j = 0 then x else y) ret)
      (init [744, 8, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 2 0)] []) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hr.trans (rsp8 rfl).symm, a.rbx.trans (ptr0_eval (Env.ofMachine st.data
      [(fb m, 744), (t, 8), (pk, 8)] (fun j ↦ if j = 0 then x else y) ret) 2).symm, trivial⟩ trivial trivial trivial
  have hm1 := hm0.withKnownBytes (r := 0) (off := 24) (n := 8) (v := .ptr 1 0)
    (known_word (x := t.toNat) (a.words (24, t.toNat) (by simp)) (by decide)
      ((ptr0_eval _ 1).trans (ofNat_toNat64 t).symm))
  have hm2 := hm1.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .var 0)
    (known_word (x := nt) (wz a.thread.word) (by decide) hx)
  exact hm2.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .var 1)
    (known_word (x := 2) (wz a.packet.word) (by decide) hy)

/-- **The creator's two references dropped**: from `503` to the loop's test. -/
theorem drop_refs (hp : NativeRustcX64.Placed code k) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hnt : 2 ≤ nt) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 503)) (hr : rspOf st.data = fb m + 8#64)
    (h14 : reg st.data .r14 = fb m + BitVec.ofNat 64 248)
    (a : TailAt rt Sc σ c P tb off T m p wp i tbs t pk nt σ1 R st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 123) ∧
      SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs st'.data) st := by
  have hnt64 : nt < 2 ^ 64 := lt_two64 (w := 8) (by decide) (a.thread.word.2 ▸ wordOf_lt_pow _ _ _)
  obtain ⟨x, hx⟩ : ∃ x, x = BitVec.ofNat 64 nt := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = BitVec.ofNat 64 2 := ⟨_, rfl⟩
  have hx1 : x ≠ 1#64 := fun hc ↦ by
    have e := congrArg BitVec.toNat (hx.symm.trans hc)
    rw [toNat_ofNat_lt hnt64] at e
    have e' : nt = 1 := e
    omega
  have hy1 : y ≠ 1#64 := by rw [hy]; decide
  have hoff : ∀ {q}, InBlks [(t, 8), (pk, 8)] q → NewAt σ m σ1 st.data.dmem q ∧
      ¬ PoolUses p wp T i tbs off st.data.dmem q ∧ OffThreads tbs off i q := fun ⟨b, hb, hq⟩ ↦ (a.counts b hb).2.2 _ hq
  have hwf := a.wfs h hs (env := Env.ofMachine st.data [(fb m, 744), (t, 8), (pk, 8)] (fun j ↦ if j = 0 then x else y)
    (Host.addrOf (k + 517)).toBitVec)
    rfl rfl
  refine (walk_df hp tC3 hwf (by
    intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> trivial) hpc (a.at503 hr hx hy)).mono fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · have hso := walk_same (Us := [(t, 8), (pk, 8)]) (Rs := []) h hwf rfl rfl hh.1 (sz := [8, 8]) rfl
      (statesOk_spec tC3_ok (by simp)).1
    have hi' := a.turn.step_new h hs (hh.1.kept_ro hwf) hso (fun q hq ↦ hq.imp .inl hoff) (hole_walk hh.1 hwf rfl)
      (hdf.trans a.turn.df)
    have hv := vals_same hs hso (fun q hq hc ↦ (new_off h hs (hoff hc).1.1).2.2 hq.std) a.vals
    obtain ⟨g1, g2, g3⟩ := tC3_regs
    exact ⟨hh.2.2, hi'.spawnInv ((hh.1.regs _ _ g1).trans (rsp8 rfl)) ((hh.1.regs _ _ g2).trans a.r13)
      ((hh.1.regs _ _ g3).trans h14) hv.lock hv.hooks hv.dlsym hv.min fun _ ↦
        ⟨hv.size (by decide), hv.hook (by decide)⟩⟩
  · have hc : (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 y (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = false :=
      hh.2.1.1
    exact absurd ((drop_test hy1).symm.trans hc) (by decide)
  · have hc : (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = false :=
      hh.2.1.1
    exact absurd ((drop_test hx1).symm.trans hc) (by decide)

/-- **The end of a turn**: from `pthread_create`'s return with a thread more. -/
theorem finish_turn (H : AttrHyps k rt Sc σ c P tb off T m p wp A E) (hsl : ∀ l ∈ ["pthread_attr_destroy", "pthread_detach"],
    SlotRead Sc σ c P tb m l) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) (hnt : 2 ≤ nt) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 491)) (hr : rspOf st.data = fb m + 8#64)
    (h15 : reg st.data .r15 = fb m + BitVec.ofNat 64 248) (hI : A.Init st.data.dmem (fb m + BitVec.ofNat 64 248))
    (h0 : (reg st.data .rax).setWidth 32 = 0#32) (a : TailAt rt Sc σ c P tb off T m p wp i tbs t pk nt σ1 R st.data)
    {x : BitVec 64} (hx : WordAt st.data.dmem (fb m + BitVec.ofNat 64 32) 8 x.toNat) (hJ : A.Joinable σ1 st.data.dmem x) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 123) ∧
      ∃ σ2, SpawnInv rt Sc σ c P tb off T m p wp i σ2 tbs st'.data) ∨ E st') st := by
  have ro1 : ∀ {l' : Label}, SlotRead Sc σ c P tb m l' → ∀ r ∈ [(gotAddr l', 8)], ReadOnly Sc σ c P tb m r :=
    fun hsl r hr ↦ by rw [List.mem_singleton] at hr; subst hr; exact hsl.1
  have r1 : ∀ r, r ∉ [1] → r < 0 + 1 + 1 → r < 0 + 1 := fun r h1 h2 ↦ ro_one (n := 1) h1 h2
  have hos : ∀ x ∈ [(24, t.toNat)], x.1 ∈ attrOs ∧ x.1 + 8 ≤ 744 := by simp [attrOs]
  have hs1 := hsl "pthread_attr_destroy" (by simp)
  have hs2 := hsl "pthread_detach" (by simp)
  let env1 : Env := { Env.ofMachine st.data [(fb m, 744), (gotAddr "pthread_attr_destroy", 8)]
    (fun _ ↦ reg st.data .rax) (Host.addrOf (k + 496)).toBitVec with roRegions := [1] }
  refine Eventually.bind (turn_walk H.placed h hs hpc a.turn a.vals tC1 (env := env1) (Us := [])
    (Rs := [(gotAddr "pthread_attr_destroy", 8)]) rfl rfl r1 nofun .nil (ro1 hs1) (fun _ _ ↦ not_inBlks_nil)
    (slot_match hs1 a.turn hr ⟨rfl, h15, trivial⟩) (by
      intro lf hlf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> trivial) rfl tC1_ok hos a.words)
    fun st1 ⟨lf, hlf, hh, hi1, hv1, hw1, hso1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- not here: a thread was made
    have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st.data .rax) (reg st.data .rax)) (BitVec.ofNat 64 0)) =
      true := hh.2.1.1
    rw [test32, h0] at hc
    exact absurd hc (by decide)
  obtain ⟨-, g2, g3, g4⟩ := tC1_regs
  have hn1 := fun q (hq : NewAt σ m σ1 st.data.dmem q) ↦ got_walk h hs hso1 hq
  have a1 : TailAt rt Sc σ c P tb off T m p wp i tbs t pk nt σ1 R st1.data :=
    ⟨hi1, hv1, hw1, a.thread.keep a.turn hn1, a.packet.keep a.turn hn1, a.apart,
      (hh.1.regs _ _ (tC1_keep _ (by simp) .r13 (by simp) (.inl (by decide)))).trans a.r13,
      (hh.1.regs _ _ (tC1_keep _ (by simp) .rbx (by simp) (.inl (by decide)))).trans a.rbx⟩
  have hx1 : reg st1.data .r12 = x := (hh.1.regs _ _ tC1_handle).trans
    ((load_word (env := env1) (r := 0) (o := 32) hx).trans (ofNat_toNat64 x))
  have hJ1 := join_walk h a.turn hso1 hJ
  have hr1 : rspOf st1.data = fb m := (hh.1.regs _ _ g2).trans (ptr0_eval env1 0)
  have hdi1 : reg st1.data .rdi = fb m + BitVec.ofNat 64 248 := hh.1.regs _ _ g3
  have hI1 : A.Init st1.data.dmem (fb m + BitVec.ofNat 64 248) :=
    A.init_frame _ _ _ hI (attr_bytes hh.1 rfl (statesOk_spec tC1_ok (by simp)).2)
  have hfo := hi1.frame_out h hr1 (o := 248) (n := 56) (by decide) (by decide) (by decide)
  by_cases hE1 : E st1
  · exact .done _ (.inr hE1)
  refine Eventually.bind (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (Spec.apply (H.libc.attrDestroy σ1) hh.2.2.1 ⟨⟨(hi1.entry (take := []) h hs hr1).1, by
    rw [hdi1]; exact hfo.1, by rw [hdi1]; exact hfo.2, by rw [hdi1]; exact fb_al h (by decide) (by decide)⟩, by
    rw [hdi1]; exact hI1⟩)) fun st2 ⟨⟨hpc2, hr2, σ2, ho2, hJ2⟩, hrun2⟩ ↦ ?_
  rw [hdi1] at ho2
  obtain ⟨⟨R2, a2⟩, hsv2, -⟩ := a1.call h hs hr1 ho2 fun _ hq ↦ hq
  have h152 : reg st2.data .r15 = fb m + BitVec.ofNat 64 248 := (hsv2 .r15 rfl).trans (hh.1.regs _ _ g4)
  -- its result
  let env2 : Env := { Env.ofMachine st2.data [(fb m, 744), (gotAddr "pthread_detach", 8)]
    (fun _ ↦ reg st2.data .rax) (Host.addrOf (k + 503)).toBitVec with roRegions := [1] }
  refine Eventually.bind (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (turn_walk H.placed h hs (hpc2.trans hh.2.2.2) a2.turn a2.vals tC2 (env := env2) (Us := [])
    (Rs := [(gotAddr "pthread_detach", 8)]) rfl rfl r1 nofun .nil (ro1 hs2) (fun _ _ ↦ not_inBlks_nil)
    (slot_match hs2 a2.turn (by rw [hr2, hr1]) ⟨rfl, h152, trivial⟩) (by
      intro lf hlf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> trivial) rfl tC2_ok hos a2.words))
    fun st3 ⟨⟨lf, hlf, hh3, hi3, hv3, hw3, hso3⟩, hrun3⟩ ↦ ?_
  obtain ⟨f1, f2, f3⟩ := tC2_regs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = true := hh3.2.1.1
    rw [test32, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact (H.sites 694 (by simp) _ hh3.2.2 (site8 h.rtp ((hh3.1.regs _ _ f1).trans (rsp8 rfl)) hi3.fr.off)
      (.inr (.inr ⟨rfl, st1, hE1, hh.2.2.1, hh.2.2.2, st2, ⟨hpc2, hr2, hc⟩, hrun2, hrun3⟩))).mono fun _ h ↦ .inr h
  have hn3 := fun q (hq : NewAt σ m σ2 st2.data.dmem q) ↦ got_walk h hs hso3 hq
  have a3 : TailAt rt Sc σ c P tb off T m p wp i tbs t pk nt σ2 R2 st3.data :=
    ⟨hi3, hv3, hw3, a2.thread.keep a2.turn hn3, a2.packet.keep a2.turn hn3, a2.apart,
      (hh3.1.regs _ _ (tC2_keep _ (by simp)).1).trans a2.r13, (hh3.1.regs _ _ (tC2_keep _ (by simp)).2).trans a2.rbx⟩
  have hr3 : rspOf st3.data = fb m := (hh3.1.regs _ _ f2).trans (ptr0_eval env2 0)
  have hdi3 : reg st3.data .rdi = x := (hh3.1.regs _ _ tC2_handle).trans ((hsv2 .r12 rfl).trans hx1)
  refine Eventually.bind (Spec.apply (H.libc.detach σ2) hh3.2.2.1 ⟨(hi3.entry (take := []) h hs hr3).1, by
    rw [hdi3]; exact join_walk h a2.turn hso3 (hJ2 x hJ1)⟩) fun st4 ⟨hpc4, hr4, σ4, ho4⟩ ↦ ?_
  obtain ⟨⟨R4, a4⟩, hsv4, -⟩ := a3.call h hs hr3 ho4 fun _ h ↦ h.elim
  exact (drop_refs H.placed h hs hnt (hpc4.trans hh3.2.2.2) (by rw [hr4, hr3])
    ((hsv4 .r14 rfl).trans (hh3.1.regs _ _ f3)) a4).mono fun st' h' ↦ .inl ⟨h'.1, σ4, h'.2⟩

/-- From `491` with an error number to `675`, with a fact `Q` that the run keeps. -/
theorem no_thread_if {Q : MachineState → Prop} (H : AttrHyps k rt Sc σ c P tb off T m p wp A E) (hF : CreateFailsIf k rt Sc σ c P tb off T m p wp A E Q)
    (hsl : SlotRead Sc σ c P tb m "pthread_attr_destroy") (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    {st : MachineState} {s f nm e x : BitVec 64} {l : Nat} (hpc : st.pc = Host.addrOf (k + 491))
    (hr : rspOf st.data = fb m + 8#64) (h15 : reg st.data .r15 = fb m + BitVec.ofNat 64 248)
    (hI : A.Init st.data.dmem (fb m + BitVec.ofNat 64 248)) (h0 : (reg st.data .rax).setWidth 32 ≠ 0#32)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R st.data) (hv : StdVals 2 tb st.data.dmem)
    (hQ : ∀ st', RunsBy Host.exe (fun _ ↦ False) st st' → Q st') : Eventually (step1 Host.exe) E st := by
  let env1 : Env := { Env.ofMachine st.data [(fb m, 744), (gotAddr "pthread_attr_destroy", 8)]
    (fun _ ↦ reg st.data .rax) (Host.addrOf (k + 496)).toBitVec with roRegions := [1] }
  refine Eventually.bind (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (turn_walk H.placed h hs hpc a.turn hv tC1 (env := env1) (Us := [])
    (Rs := [(gotAddr "pthread_attr_destroy", 8)]) rfl rfl (fun r h1 h2 ↦ ro_one (n := 1) h1 h2) nofun .nil
    (fun r hr ↦ by rw [List.mem_singleton] at hr; subst hr; exact hsl.1) (fun _ _ ↦ not_inBlks_nil)
    (slot_match hsl a.turn hr ⟨rfl, h15, trivial⟩) (by
      intro lf hlf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> trivial) rfl tC1_ok
      (L := [(24, t.toNat), (168, v)]) (by simp [attrOs]) a.words))
    fun st1 ⟨⟨lf, hlf, hh, hi1, hv1, hw1, hso1⟩, hrun⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have hk : ∀ r ∈ [Reg64.r13, .rbx, .r12, .r14], reg st1.data r = reg st.data r := fun r hr ↦
      hh.1.regs _ _ (tC1_keep _ (by simp) r hr (.inr rfl))
    exact hF _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh.2.2 ((hh.1.regs _ _ tC1_regs.1).trans (rsp8 rfl))
      ⟨hi1, hw1, a.given.keep fun q hq ↦ a.turn.blk_same h hs hso1 hq not_inBlks_nil, (hk .r12 (by simp)).trans a.r12,
        (hk .r13 (by simp)).trans a.r13, (hk .r14 (by simp)).trans a.r14, (hk .rbx (by simp)).trans a.rbx⟩ hv1
      (A.init_frame _ _ _ hI (attr_bytes hh.1 rfl (statesOk_spec tC1_ok (by simp)).2)) (hQ _ hrun)
  · have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st.data .rax) (reg st.data .rax)) (BitVec.ofNat 64 0)) =
      false := hh.2.1.1
    rw [test32, Bool.not_eq_false', decide_eq_true_eq] at hc
    exact absurd hc h0

/-- From `491` with an error number to `675`. -/
theorem no_thread (H : AttrHyps k rt Sc σ c P tb off T m p wp A E) (hF : CreateFails k rt Sc σ c P tb off T m p wp A E)
    (hsl : SlotRead Sc σ c P tb m "pthread_attr_destroy") (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    {st : MachineState} {s f nm e x : BitVec 64} {l : Nat} (hpc : st.pc = Host.addrOf (k + 491))
    (hr : rspOf st.data = fb m + 8#64) (h15 : reg st.data .r15 = fb m + BitVec.ofNat 64 248)
    (hI : A.Init st.data.dmem (fb m + BitVec.ofNat 64 248)) (h0 : (reg st.data .rax).setWidth 32 ≠ 0#32)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R st.data) (hv : StdVals 2 tb st.data.dmem) :
    Eventually (step1 Host.exe) E st :=
  no_thread_if (Q := fun _ ↦ True) H (fun i tbs t s f pk nm e l v x σ1 R st h1 h2 h3 h4 h5 _ ↦ hF i tbs t s f pk nm e l v x σ1 R st h1 h2 h3 h4 h5) hsl h hs hpc hr h15 hI h0 a hv fun _ _ ↦ trivial

/-- **One turn of the spawn loop**, from what its three parts take. -/
theorem spawn_turn (H : TurnHyps rt Sc off k tb A E) : SpawnTurnOr rt Sc off k tb E := by
  intro σ c P T m p wp h hs i hi1 hiT σ1 tbs st hpc hi
  obtain ⟨H1, H2, H3⟩ := H σ c P T m p wp h hs
  have hT : T < 2 ^ 64 := lt_two64 (w := 8) (by decide) (hi.w40.2 ▸ wordOf_lt_pow _ _ _)
  refine Eventually.bind (turn_first H1 h hs (by omega) hpc hi) fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (to_create H2 h hs h1) fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨t, s, f, pk, nm, e, l, n, σ2, R2, h2⟩
  · exact .done _ (.inr h2)
  by_cases hE2 : E st2
  · exact .done _ (.inr hE2)
  refine Eventually.bind (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (H3.create i tbs t s f pk nm e l n σ2 R2 st2 hi1 hiT h2)) fun st3 ⟨h3, hrun⟩ ↦ ?_
  rcases h3 with h3 | ⟨hpc3, hr3, h15, hI, ⟨h0, nt, hnt, σ3, R3, tbs', a, x, hx, hJ⟩ | ⟨h0, σ3, R3, a, hv3⟩⟩
  · exact .done _ (.inr h3)
  · exact (finish_turn H2 H3.slots h hs hnt hpc3 hr3 h15 hI h0 a hx hJ).mono fun _ h' ↦
      h'.imp_left fun ⟨h1, σ4, h4⟩ ↦ ⟨h1, σ4, tbs', h4⟩
  · exact (no_thread_if H2 H3.fails (H3.slots _ (by simp)) h hs hpc3 hr3 h15 hI h0 a hv3
      fun _ hr' ↦ CallRefused.later ⟨st2, hE2, h2.pc, h2.ret, st3, ⟨hpc3.trans h2.ret.symm, hr3.trans (congrArg (· + 8#64) h2.rsp.symm), h0⟩, hrun, .refl _⟩ hr').mono fun _ h ↦ .inr h

end Turn

end

#guard_axioms spawn_turn

end ProverAsm.Runtime.X64.PoolInit
