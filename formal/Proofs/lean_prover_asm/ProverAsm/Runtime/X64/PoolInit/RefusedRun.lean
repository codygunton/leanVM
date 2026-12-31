module

public import ProverAsm.Runtime.X64.PoolInit.RefusedWalks
import ProverAsm.Heavy

/-!
# From a refused thread to a named end (x86-64)

`create_refused` and `twice_refused`: from the two places where the closure of `POOL`'s setup has seen that it gets no thread (`675`, after
`pthread_create`, and `700`, after the second `pthread_attr_setstacksize`), every run comes to a `RefusedEnd`.

The way: `drop_init`, `destroy_attr` in the two orders of the code; `drop_packet` and `drop_thread` from `709`, where the two meet; the message, from
`721`, is a hypothesis that the pinned code does not meet as it is stated (`MessageEnds`). Each drops the last reference, since the start block held the only others.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverAsm.Runtime.Hrk (CallerBytes)
open ProverX64V3Clmul.Pool.ParallelPoolClosure02
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)
open ProverX64V3Clmul.DispKit (Runs eventually_runsBy)

@[expose] public section

/-- **At directive `j`, with the packet and the `Thread` left**, one reference to each: RBX the packet, and at `24` of the frame the `Thread`. -/
structure LeftAt [Host] (k j : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) (pk t nm : BitVec 64)
    (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = fb m + 8#64
  rbx : reg st.data .rbx = pk
  word : WordAt st.data.dmem (fb m + BitVec.ofNat 64 24) 8 t.toNat
  packet : PacketLeft st.data.dmem pk 1
  thread : ThreadLeft st.data.dmem t nm l 1
  held : ∃ σ1 R, Refused rt Sc σ c P tb m σ1 [(pk, 48), (t, 48), (nm, l)] R st.data

end

public section

section Small

variable {d d' : DataMem} {pk t nm : BitVec 64} {l n : Nat}

theorem PacketLeft.keep (h : PacketLeft d pk n) (he : ∀ q, InRange pk 48 q → d'.get? q = d.get? q) : PacketLeft d' pk n :=
  ⟨word_blk0 (n := 48) (by decide) (by decide) he h.1, word_blk (o := 8) (n := 48) (by decide) (by decide) he h.2.1,
    word_blk (o := 16) (n := 48) (by decide) (by decide) he h.2.2.1, word_blk (o := 24) (n := 48) (by decide) (by decide) he h.2.2.2⟩

theorem ThreadLeft.keep (h : ThreadLeft d t nm l n) (he : ∀ q, InRange t 48 q → d'.get? q = d.get? q) : ThreadLeft d' t nm l n :=
  ⟨word_blk0 (n := 48) (by decide) (by decide) he h.1, word_blk (o := 8) (n := 48) (by decide) (by decide) he h.2.1,
    word_blk (o := 24) (n := 48) (by decide) (by decide) he h.2.2.1, word_blk (o := 32) (n := 48) (by decide) (by decide) he h.2.2.2⟩

end Small

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp e : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m : MachineData} {Bs R : List Topo.Blk} {A : Attrs}
  {pk t nm s f : BitVec 64} {l : Nat} {st : MachineState}

/-- A run with the fact that it is one. -/
private theorem runs {Q : MachineState → Prop} (h : Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) (fun st' ↦ Q st' ∧ Runs Host.exe st st') st := eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h

omit [Host] in
/-- The error that the closure makes from an operating system's code. -/
private theorem error_word (x : BitVec 64) : BinOp.apply .or .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 32)) (BitVec.ofNat 64 2) =
    x <<< 32 ||| 2#64 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rfl

/-- A word of the frame across a call. -/
private theorem frame_word (h : ClosurePre rt Sc σ c P T m) {d d' : MachineData} {G : BitVec 64 → Prop} {o v : Nat} (ho : o + 8 ≤ 744)
    (hk : ∀ q, InRange (fb m) 744 q → ¬ G q → d'.dmem.get? q = d.dmem.get? q)
    (hG : ∀ q, InRange (fb m + BitVec.ofNat 64 o) 8 q → ¬ G q) (hw : WordAt d.dmem (fb m + BitVec.ofNat 64 o) 8 v) :
    WordAt d'.dmem (fb m + BitVec.ofNat 64 o) 8 v := hw.of_agree fun j hj ↦
  have hq := inRange_ofNat (a := fb m + BitVec.ofNat 64 o) hj (Nat.lt_trans hj (by decide))
  hk _ (in_sub (fb_noWrap h.rtp) ho hq) (hG _ hq)

/-- The environment of a walk that has the frame only. -/
private abbrev env0 (st : MachineState) (m : MachineData) (ret : Int64) : Env :=
  Env.ofMachine st.data [(fb m, 744)] (fun _ ↦ reg st.data .rax) ret.toBitVec

private theorem match0 {ret : Int64} (hr : rspOf st.data = fb m + 8#64) : Match (env0 st m ret) (init [744] [(.rsp, .ptr 0 8)]) st.data :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans (rsp8 rfl).symm, trivial⟩ trivial trivial trivial

private theorem match_rax {ret : Int64} (hr : rspOf st.data = fb m + 8#64) : Match (env0 st m ret) raxS st.data :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans (rsp8 rfl).symm, rfl, trivial⟩ trivial trivial trivial

/-- **A walk that has the frame only.** -/
private theorem walk0 (H : RefusedHyps k rt Sc σ c P tb T m A e) {j : Nat} (hpc : st.pc = Host.addrOf (k + j))
    (hi : Refused rt Sc σ c P tb m σ1 Bs R st.data) {cuts : List Nat} {S : SState} {lv : List Leaf}
    (hw : run code jumpTargets cuts j S = some lv) {ret : Int64} (hm : Match (env0 st m ret) S st.data)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk (env0 st m ret) k) (hok : ∀ lf ∈ lv, refusedOk [] lf.S.mem = true) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ lf ∈ lv, lf.Holds (env0 st m ret) k st' ∧ Refused rt Sc σ c P tb m σ1 Bs R st'.data ∧
      ∀ q, InBlks Bs q → st'.data.dmem.get? q = st.data.dmem.get? q) st :=
  (refused_walk (Us := []) (Rs := []) H.placed H.pre H.ready hpc hi hw rfl rfl (fun _ _ h ↦ h) nofun .nil nofun hm hret rfl hok).mono
    fun _ ⟨lf, hlf, hh, hi', hso⟩ ↦ ⟨lf, hlf, hh, hi', fun _ hq ↦ hi.blk_same H.pre H.ready hso hq not_inBlks_nil⟩

/-! ## The drops -/

/-- A byte of the other blocks is in none that a call takes. -/
private theorem disjoint_blks {take B : List Topo.Blk} (hi : Refused rt Sc σ c P tb m σ1 (take ++ B) R st.data) {q : BitVec 64}
    (hB : InBlks B q) : ¬ InBlks take q := fun ⟨b', hb', hq'⟩ ↦
  let ⟨b, hb, hq⟩ := hB
  off_of_apart ((List.pairwise_append.1 hi.apart).2.2 b' hb' b hb) (hi.sized (List.mem_append_left _ hb')).2
    (hi.sized (List.mem_append_right _ hb)).2 hq hq'

/-- The word at `24` of the frame across a call that writes no more than the attributes. -/
private theorem word24 (H : RefusedHyps k rt Sc σ c P tb T m A e) {d d' : MachineData} {G : BitVec 64 → Prop} {v : Nat}
    (hG : ∀ q, G q → InRange (fb m + BitVec.ofNat 64 248) 56 q)
    (hk : ∀ q, InRange (fb m) 744 q → ¬ G q → d'.dmem.get? q = d.dmem.get? q) (hw : WordAt d.dmem (fb m + BitVec.ofNat 64 24) 8 v) :
    WordAt d'.dmem (fb m + BitVec.ofNat 64 24) 8 v :=
  frame_word H.pre (by decide) hk (fun q hq hg ↦ by
    have h1 := (fb_in H.pre.rtp (o := 24) (n := 8) (by decide) (by decide)).1 hq
    have h2 := (fb_in H.pre.rtp (o := 248) (n := 56) (by decide) (by decide)).1 (hG q hg)
    omega) hw

/-- **The packet's last reference dropped**: from `709` to `714`. -/
private theorem drop_packet (H : RefusedHyps k rt Sc σ c P tb T m A e) (a : LeftAt k 709 rt Sc σ c P tb m pk t nm l st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 714) ∧ rspOf st'.data = fb m + 8#64 ∧
      reg st'.data .r14 = reg st.data .r14 ∧ WordAt st'.data.dmem (fb m + BitVec.ofNat 64 24) 8 t.toNat ∧ ThreadLeft st'.data.dmem t nm l 1 ∧
      ∃ σ1 R, Refused rt Sc σ c P tb m σ1 [(t, 48), (nm, l)] R st'.data) st := by
  obtain ⟨hpc, hr, hbx, hw, hp, ht, σ1, R, hi⟩ := a
  have hi0 : Refused rt Sc σ c P tb m σ1 ([(pk, 48)] ++ [(t, 48), (nm, l)]) R st.data := hi
  let env : Env := Env.ofMachine st.data [(fb m, 744), (pk, 48)] (fun _ ↦ 0) (Host.addrOf (k + 714)).toBitVec
  have hm : Match env packetS st.data := by
    have h1 : Match env (init [744, 48] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans (rsp8 rfl).symm, hbx.trans (ptr0_eval env 1).symm, trivial⟩ trivial trivial trivial
    exact h1.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .lit 1) (known_word (x := 1) (wz hp.1) (by decide) rfl)
  refine Eventually.bind (refused_walk (Us := [(pk, 48)]) (Rs := []) H.placed H.pre H.ready hpc hi rC1 (env := env) rfl rfl
    (fun _ _ h ↦ h) (fun b hb ↦ by
      obtain rfl := List.mem_singleton.1 hb
      exact ⟨.inl (.head _), Nat.le_of_ble_eq_true rfl⟩) (List.pairwise_singleton _ _) nofun hm (by
      intro lf hlf
      obtain rfl := List.mem_singleton.1 hlf
      trivial) rfl fun lf hlf ↦ by
      obtain rfl := List.mem_singleton.1 hlf
      exact refused_leaves.2.2 _ (by simp)) fun st1 ⟨lf, hlf, hh, hi1, hso⟩ ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨g1, g2, g3⟩ := rC1_ok
  obtain ⟨f1, f2, f3⟩ := rC1_off
  have hr1 : rspOf st1.data = fb m := (hh.1.regs _ _ g1).trans (ptr0_eval env 0)
  have hdi : reg st1.data .rdi = pk := (hh.1.regs _ _ g2).trans (ptr0_eval env 1)
  have hw1 : WordAt st1.data.dmem (fb m + BitVec.ofNat 64 24) 8 t.toNat := word_kept hh.1 (r := 0) (b := fb m) (n := 744) rfl (by decide) f1 hw
  have hz : WordAt st1.data.dmem (pk + BitVec.ofNat 64 0) 8 0 := wordAt_leaf hh.1 (r := 1) (b := pk) (n := 48) rfl (by decide) (by decide)
    (by decide) rfl f2
  have hk : ∀ {o x : Nat}, 8 ≤ o → o + 8 ≤ 32 → WordAt st.data.dmem (pk + BitVec.ofNat 64 o) 8 x →
      WordAt st1.data.dmem (pk + BitVec.ofNat 64 o) 8 x := fun {o x} h1 h2 h3 ↦
    word_kept hh.1 (r := 1) (b := pk) (n := 48) rfl (by omega) (fun j hj ↦ by
      have h4 := f3 (o - 8 + j) (by omega)
      rwa [show 8 + (o - 8 + j) = o + j by omega] at h4) h3
  have hp1 : PacketLeft st1.data.dmem pk 0 := ⟨by rwa [BitVec.add_zero] at hz, hk (o := 8) (by decide) (by decide) hp.2.1,
    hk (o := 16) (by decide) (by decide) hp.2.2.1, hk (o := 24) (by decide) (by decide) hp.2.2.2⟩
  have ht1 : ThreadLeft st1.data.dmem t nm l 1 := ht.keep fun q hq ↦
    hi.blk_same H.pre H.ready hso ⟨(t, 48), .tail _ (.head _), hq⟩ (disjoint_blks hi0 ⟨(t, 48), .head _, hq⟩)
  have hi1' : Refused rt Sc σ c P tb m σ1 ([(pk, 48)] ++ [(t, 48), (nm, l)]) R st1.data := hi1
  refine (Spec.apply (H.drops.packet σ1 pk) hh.2.2.1 ⟨hi1'.entry H.pre H.ready hr1, hdi, hp1⟩).mono fun st2 ⟨hpc2, hr2, σ2, he⟩ ↦ ?_
  obtain ⟨⟨R2, hi2⟩, hf2, hb2⟩ := hi1'.call H.pre H.ready hr1 he (fun _ h ↦ h.elim) fun q hq ↦ disjoint_blks hi1' hq
  exact ⟨hpc2.trans hh.2.2.2, hr2.trans (congrArg (· + 8#64) hr1), (he.post.1.1 .r14 rfl).trans (hh.1.regs _ _ g3),
    word24 H (fun _ h ↦ h.elim) hf2 hw1, ht1.keep fun q hq ↦ hb2 q ⟨(t, 48), .head _, hq⟩, σ2, R2, hi2⟩

/-- **The `Thread`'s last reference dropped**: from `714` to the message. -/
private theorem drop_thread (H : RefusedHyps k rt Sc σ c P tb T m A e) (hpc : st.pc = Host.addrOf (k + 714))
    (hr : rspOf st.data = fb m + 8#64) (herr : RefusedError (reg st.data .r14))
    (hw : WordAt st.data.dmem (fb m + BitVec.ofNat 64 24) 8 t.toNat) (ht : ThreadLeft st.data.dmem t nm l 1)
    (hi : Refused rt Sc σ c P tb m σ1 [(t, 48), (nm, l)] R st.data) :
    Eventually (step1 Host.exe) (PrintAt k rt Sc σ c P tb m) st := by
  let env : Env := Env.ofMachine st.data [(fb m, 744), (t, 48)] (fun _ ↦ 0) (Host.addrOf (k + 720)).toBitVec
  have hm : Match env innerS st.data := by
    have h1 : Match env (init [744, 48] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans (rsp8 rfl).symm, trivial⟩ trivial trivial trivial
    exact (h1.withKnownBytes (r := 0) (off := 24) (n := 8) (v := .ptr 1 0) (known_word (x := t.toNat) hw (by decide)
      ((ptr0_eval env 1).trans (ofNat_toNat64 t).symm))).withKnownBytes (r := 1) (off := 0) (n := 8) (v := .lit 1)
        (known_word (x := 1) (wz ht.1) (by decide) rfl)
  refine Eventually.bind (refused_walk (Us := [(t, 48)]) (Rs := []) H.placed H.pre H.ready hpc hi rC2 (env := env) rfl rfl
    (fun _ _ h ↦ h) (fun b hb ↦ by
      obtain rfl := List.mem_singleton.1 hb
      exact ⟨.inl (.head _), Nat.le_of_ble_eq_true rfl⟩) (List.pairwise_singleton _ _) nofun hm (by
      intro lf hlf
      obtain rfl := List.mem_singleton.1 hlf
      trivial) rfl fun lf hlf ↦ by
      obtain rfl := List.mem_singleton.1 hlf
      exact refused_leaves.2.2 _ (by simp)) fun st1 ⟨lf, hlf, hh, hi1, _⟩ ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨g1, g2, g3⟩ := rC2_ok
  obtain ⟨f2, f3⟩ := rC2_off
  have hr1 : rspOf st1.data = fb m := (hh.1.regs _ _ g1).trans (ptr0_eval env 0)
  have hdi : reg st1.data .rdi = t := (hh.1.regs _ _ g2).trans (ptr0_eval env 1)
  have hz : WordAt st1.data.dmem (t + BitVec.ofNat 64 0) 8 0 := wordAt_leaf hh.1 (r := 1) (b := t) (n := 48) rfl (by decide) (by decide)
    (by decide) rfl f2
  have hk : ∀ {o x : Nat}, 8 ≤ o → o + 8 ≤ 40 → WordAt st.data.dmem (t + BitVec.ofNat 64 o) 8 x →
      WordAt st1.data.dmem (t + BitVec.ofNat 64 o) 8 x := fun {o x} h1 h2 h3 ↦
    word_kept hh.1 (r := 1) (b := t) (n := 48) rfl (by omega) (fun j hj ↦ by
      have h4 := f3 (o - 8 + j) (by omega)
      rwa [show 8 + (o - 8 + j) = o + j by omega] at h4) h3
  have ht1 : ThreadLeft st1.data.dmem t nm l 0 := ⟨by rwa [BitVec.add_zero] at hz, hk (o := 8) (by decide) (by decide) ht.2.1,
    hk (o := 24) (by decide) (by decide) ht.2.2.1, hk (o := 32) (by decide) (by decide) ht.2.2.2⟩
  have hi1' : Refused rt Sc σ c P tb m σ1 ([(t, 48), (nm, l)] ++ []) R st1.data := hi1
  refine (Spec.apply (H.drops.thread σ1 t nm l) hh.2.2.1 ⟨hi1'.entry H.pre H.ready hr1, hdi, ht1⟩).bind fun st2 ⟨hpc2, hr2, σ2, he⟩ ↦ ?_
  obtain ⟨⟨R2, hi2⟩, -, -⟩ := hi1'.call H.pre H.ready hr1 he (fun _ h ↦ h.elim) fun q hq ↦ absurd hq not_inBlks_nil
  refine (walk0 H (hpc2.trans hh.2.2.2) hi2 rC3 (ret := 0) (match0 (hr2.trans (congrArg (· + 8#64) hr1))) (by
      intro lf hlf
      obtain rfl := List.mem_singleton.1 hlf
      trivial) fun lf hlf ↦ by
      obtain rfl := List.mem_singleton.1 hlf
      exact refused_leaves.1 _ (by simp)).mono fun st3 ⟨lf, hlf, hh3, hi3, _⟩ ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  refine ⟨hh3.2.2, (hh3.1.regs _ _ rC3_ok.1).trans (rsp8 rfl), ?_, σ2, R2, hi3⟩
  rw [show reg st3.data .r14 = reg st.data .r14 from
    (hh3.1.regs _ _ rC3_ok.2).trans ((he.post.1.1 .r14 rfl).trans (hh.1.regs _ _ g3))]
  exact herr

/-- **From `709` to an end.** -/
private theorem finish_refused (H : RefusedHyps k rt Sc σ c P tb T m A e) (a : LeftAt k 709 rt Sc σ c P tb m pk t nm l st)
    (herr : RefusedError (reg st.data .r14)) : Eventually (step1 Host.exe) (RefusedEnd k e st) st := by
  refine Eventually.bind (runs (drop_packet H a)) fun st1 ⟨⟨h1, h2, h3, h4, h5, σ2, R2, h6⟩, r1⟩ ↦ ?_
  refine Eventually.bind (runs (drop_thread H h1 h2 (h3 ▸ herr) h4 h5 h6)) fun st2 ⟨h7, r2⟩ ↦ ?_
  exact (H.message _ h7).mono fun _ h ↦ h.from (r1.trans r2)

/-- **The start block dropped**, with the closure in it. -/
private theorem drop_init (H : RefusedHyps k rt Sc σ c P tb T m A e) {j : Nat} (hpc : st.pc = Kraken.label! dropInitLabel)
    (hret : retOf st.data = Host.addrOf (k + j)) (hr : rspOf st.data = fb m) (hdi : reg st.data .rdi = s) (hbx : reg st.data .rbx = pk)
    (hw : WordAt st.data.dmem (fb m + BitVec.ofNat 64 24) 8 t.toNat) (hg : Given st.data.dmem p t s f pk nm i l)
    (hi : Refused rt Sc σ c P tb m σ1 (heldBlks t s f pk nm l) R st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ LeftAt k j rt Sc σ c P tb m pk t nm l st' ∧ reg st'.data .r15 = reg st.data .r15 ∧
      ∀ q, InRange (fb m) 744 q → st'.data.dmem.get? q = st.data.dmem.get? q) st := by
  have hi' : Refused rt Sc σ c P tb m σ1 (heldBlks t s f pk nm l ++ []) R st.data := hi
  obtain ⟨⟨hv, hvo⟩, hv1, hv2, hv3⟩ := H.vtable
  have hvn : NoWrap (addrOf threadVtableLabel) 32 := hv.2.1
  have hvk := fun q hq ↦ hi.ro_keep hv hvo (q := q) hq
  have hvm : ∀ q, InRange (addrOf threadVtableLabel) 32 q → ((st.data.dmem.get? q).isSome ∧ ¬ σ1.own q) ∧ ¬ scratchRet st.data Sc q ∧
      ¬ InBlks (heldBlks t s f pk nm l) q := fun q hq ↦ by
    have h1 := hv.2.2.2 q hq
    have h2 := mapped_inRange hv.2.2.1 hq
    have h3 : ¬ σ.own q := fun ho ↦ h1.1 (.inl (.inr (.inr (.inl ho))))
    exact ⟨hi.mine h2 h3, fun hc ↦ h1.2 (call_stack_sub H.pre hr hc), fun hb ↦ (hi.new q hb).elim h3 (not_isNone_of_isSome h2)⟩
  have hvi : ∀ y < 32, InRange (addrOf threadVtableLabel) 32 (addrOf threadVtableLabel + BitVec.ofNat 64 y) := fun y hy ↦
    inRange_ofNat hy (Nat.lt_trans hy (by decide))
  have hvw : VtableWords st.data.dmem := ⟨word_blk0 (n := 32) (by decide) (by decide) hvk hv1, word_blk (o := 8) (n := 32) (by decide) (by decide) hvk hv2, hv3⟩
  refine (Spec.apply (H.drops.init σ1 p t s f pk nm i l) hpc ⟨hi'.entry H.pre H.ready hr, hdi, hg, hvw,
    ⟨fun y hy ↦ (hvm _ (hvi y hy)).1.1, hvn, fun y hy ↦ ⟨(hvm _ (hvi y hy)).1.2, (hvm _ (hvi y hy)).2.1⟩⟩, fun q hq ↦ (hvm q hq).2.2⟩).mono
    fun st2 ⟨hpc2, hr2, ⟨σ2, he⟩, h1, h2⟩ ↦ ?_
  obtain ⟨⟨R2, hi2⟩, hf, -⟩ := hi'.call H.pre H.ready hr he (fun _ h ↦ h.elim) fun q hq ↦ absurd hq not_inBlks_nil
  exact ⟨⟨hpc2.trans hret, hr2.trans (congrArg (· + 8#64) hr), (he.post.1.1 .rbx rfl).trans hbx, word24 H (fun _ h ↦ h.elim) hf hw, h1, h2,
    σ2, R2, hi2⟩, he.post.1.1 .r15 rfl, fun q hq ↦ hf q hq id⟩

/-- **The attributes destroyed.** -/
private theorem destroy_attr (H : RefusedHyps k rt Sc σ c P tb T m A e) {j : Nat} (hpc : st.pc = Kraken.label! "pthread_attr_destroy")
    (hret : retOf st.data = Host.addrOf (k + j)) (hr : rspOf st.data = fb m) (hdi : reg st.data .rdi = fb m + BitVec.ofNat 64 248)
    (hI : A.Init st.data.dmem (fb m + BitVec.ofNat 64 248)) (hi : Refused rt Sc σ c P tb m σ1 Bs R st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + j) ∧ rspOf st'.data = fb m + 8#64 ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ (∃ σ2 R2, Refused rt Sc σ c P tb m σ2 Bs R2 st'.data) ∧
      (∀ v, WordAt st.data.dmem (fb m + BitVec.ofNat 64 24) 8 v → WordAt st'.data.dmem (fb m + BitVec.ofNat 64 24) 8 v) ∧
      (∀ q, InBlks Bs q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ((reg st'.data .rax).setWidth 32 ≠ 0#32 → DestroyRefused k j st st')) st := by
  have h := H.pre
  have hi' : Refused rt Sc σ c P tb m σ1 ([] ++ Bs) R st.data := hi
  have hin : ∀ y < 56, InRange (fb m + BitVec.ofNat 64 248) 56 (fb m + BitVec.ofNat 64 248 + BitVec.ofNat 64 y) := fun y hy ↦
    inRange_ofNat hy (by omega)
  have hsr : ∀ {q}, InRange (fb m + BitVec.ofNat 64 248) 56 q → scratchRet m (Sc + 736) q := fun hq ↦
    fb_sr h.rtp (by decide) (by decide) hq
  have hbytes : CallerBytes σ1 Sc st.data (fb m + BitVec.ofNat 64 248) 56 := by
    refine ⟨fun y hy ↦ ?_, fb_part h.rtp (by decide), fun y hy ↦ ?_⟩
    · have hs := stack_mine h.rtp (hsr (hin y hy))
      exact (hi.mine hs.1 hs.2).1
    · have hs := stack_mine h.rtp (hsr (hin y hy))
      refine ⟨(hi.mine hs.1 hs.2).2, fun hc ↦ ?_⟩
      have h1 := h.rtp.1.1
      have e1 := (fb_in h.rtp (by decide) (by decide)).1 (hin y hy)
      have e2 := (call_stack h hr).1 hc
      omega
  have hgot : GotApart (fb m + BitVec.ofNat 64 248) 56 := fun l hl y hy hq ↦
    (got_mine h.rtp hl (inRange_ofNat hy (by omega))).2.2 (hsr hq)
  refine (runs (Spec.apply (H.destroy σ1) hpc ⟨⟨(hi'.entry h H.ready hr).1, by rw [hdi]; exact hbytes, by rw [hdi]; exact hgot, by
    rw [hdi]; exact fb_al h (by decide) (by decide)⟩, by rw [hdi]; exact hI⟩)).mono fun st2 ⟨⟨hpc2, hr2, σ2, ho, _⟩, r2⟩ ↦ ?_
  rw [hdi] at ho
  have he := lib_effect ho
  have h736 : NoWrap (fb m) 736 := by
    have h1 := fb_noWrap h.rtp
    unfold NoWrap at h1 ⊢
    omega
  obtain ⟨hR2, hf, hb⟩ := hi'.call h H.ready hr he (fun q hq ↦ in_sub (o := 248) (n := 56) h736 (by decide) hq) fun _ _ ↦ not_inBlks_nil
  exact ⟨hpc2.trans hret, hr2.trans (congrArg (· + 8#64) hr), he.post.1.1, ⟨σ2, hR2⟩, fun v hv ↦ word24 H (fun _ h ↦ h) hf hv, hb,
    fun hne ↦ ⟨st, .refl _, hpc, hret, st2, ⟨hpc2, hr2, hne⟩, r2, .refl _⟩⟩

/-- The slot of `pthread_attr_destroy`, read-only and off `OS_FUNCTIONS`. -/
private theorem slot_ro (H : RefusedHyps k rt Sc σ c P tb T m A e) : ∀ r ∈ [(gotAddr "pthread_attr_destroy", 8)],
    ReadOnly Sc σ c P tb m r ∧ ∀ q, InRange r.1 r.2 q → ¬ InRange (addrOf hrkOsFunctions) 8 q := fun r hr ↦ by
  obtain rfl := List.mem_singleton.1 hr
  exact ⟨H.slot.1, H.ready.slot⟩

/-! ## The two ways to `709` -/

/-- **From `680` to `pthread_attr_destroy`'s return**: `OS_FUNCTIONS` set, the attributes destroyed. -/
private theorem os_destroy (H : RefusedHyps k rt Sc σ c P tb T m A e) (b : LeftAt k 680 rt Sc σ c P tb m pk t nm l st)
    (hI : A.Init st.data.dmem (fb m + BitVec.ofNat 64 248)) :
    Eventually (step1 Host.exe) (fun st' ↦ LeftAt k 687 rt Sc σ c P tb m pk t nm l st' ∧
      ((reg st'.data .rax).setWidth 32 ≠ 0#32 → DestroyRefused k 687 st st')) st := by
  obtain ⟨hpc2, hr2, hbx2, hw2, hp2, ht2, σ2, R2, hi2⟩ := b
  have hosm : Mapped st.data.dmem (addrOf hrkOsFunctions) 8 := fun y hy ↦ by
    have h1 := H.ready.mine (inRange_ofNat (a := addrOf hrkOsFunctions) hy (Nat.lt_trans hy (by decide)))
    exact (hi2.mine h1.1 h1.2.1).1
  let env : Env := { Env.ofMachine st.data [(fb m, 744), (addrOf hrkOsFunctions, 8), (gotAddr "pthread_attr_destroy", 8)]
    (fun _ ↦ BitVec.ofNat 64 (wordOf st.data.dmem (addrOf hrkOsFunctions) 8)) (Host.addrOf (k + 687)).toBitVec with roRegions := [2] }
  have hm : Match env osS st.data := by
    have h1 : Match env (initRo [2] [744, 8, 8] [(.rsp, .ptr 0 8)] [(hrkOsFunctions, 1), (gotLabel "pthread_attr_destroy", 2)]) st.data :=
      match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨hr2.trans (rsp8 rfl).symm, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial trivial
    exact (h1.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .var 0) (known_word (wz ⟨hosm, rfl⟩) (by decide) rfl)).withKnownBytes
      (r := 2) (off := 0) (n := 8) (v := .label "pthread_attr_destroy") (known_word (x := (Kraken.label! "pthread_attr_destroy").toBitVec.toNat)
        (wz (hi2.ro_word H.slot.1 H.ready.slot H.slot.2)) (by decide) (ofNat_toNat64 _).symm)
  refine Eventually.bind (runs (refused_walk (Us := [(addrOf hrkOsFunctions, 8)]) (Rs := [(gotAddr "pthread_attr_destroy", 8)]) H.placed H.pre
    H.ready hpc2 hi2 rA2 (env := env) rfl rfl (fun r h1 h2 ↦ ro_one (n := 2) h1 h2) (fun b hb ↦ by
      obtain rfl := List.mem_singleton.1 hb
      exact ⟨.inr rfl, Nat.le_of_ble_eq_true rfl⟩) (List.pairwise_singleton _ _) (slot_ro H) hm (by
      intro lf hlf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> trivial) rfl fun lf hlf ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl
      · exact refused_leaves.2.1 _ (.head _)
      · exact refused_leaves.2.1 _ (.tail _ (.head _)))) fun st3 ⟨⟨lf, hlf, hh3, hi3, hso3⟩, r3⟩ ↦ ?_
  have hS : lf.S ∈ [rA2.S0, rA2.S1] ∧ lf.stop = .call "pthread_attr_destroy" 687 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · exact ⟨.head _, rfl⟩
    · exact ⟨.tail _ (.head _), rfl⟩
  obtain ⟨g4, g5, g6, -⟩ := rA2_ok _ hS.1
  have hof := rA2_off _ hS.1
  have hst := hh3.2.2
  rw [hS.2] at hst
  have hb3 : ∀ q, InBlks [(pk, 48), (t, 48), (nm, l)] q → st3.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hi2.blk_same H.pre H.ready hso3 hq fun hc ↦ (got_off H.pre H.ready (hi2.new q hq)).2 (inBlks_single.1 hc)
  refine (destroy_attr H (j := 687) hst.1 hst.2 ((hh3.1.regs _ _ g4).trans (ptr0_eval env 0)) (hh3.1.regs _ _ g5)
    (A.init_frame _ _ _ hI (attr_bytes hh3.1 rfl hof)) hi3).mono fun st4 ⟨hpc4, hr4, hs4, ⟨σ4, R4, hi4⟩, hw4, hb4, hd4⟩ ↦ ?_
  have hb : ∀ q, InBlks [(pk, 48), (t, 48), (nm, l)] q → st4.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    (hb4 q hq).trans (hb3 q hq)
  exact ⟨⟨hpc4, hr4, (hs4 .rbx rfl).trans ((hh3.1.regs _ _ g6).trans hbx2),
    hw4 _ (word_kept hh3.1 (r := 0) (b := fb m) (n := 744) rfl (by decide) (hof 24 (by decide)) hw2),
    hp2.keep fun q hq ↦ hb q ⟨_, .head _, hq⟩, ht2.keep fun q hq ↦ hb q ⟨_, .tail _ (.head _), hq⟩, σ4, R4, hi4⟩, fun hc ↦ (hd4 hc).from r3⟩

/-- **From `687` to an end**: the result of `pthread_attr_destroy`, whose call a run from `s0` made. -/
private theorem from687 (H : RefusedHyps k rt Sc σ c P tb T m A e) {s0 : MachineState} (b : LeftAt k 687 rt Sc σ c P tb m pk t nm l st)
    (hd : (reg st.data .rax).setWidth 32 ≠ 0#32 → DestroyRefused k 687 s0 st) (hr0 : Runs Host.exe s0 st) :
    Eventually (step1 Host.exe) (RefusedEnd k e s0) st := by
  obtain ⟨hpc, hr, hbx, hw, hp, ht, σ1, R, hi⟩ := b
  refine Eventually.bind (runs (walk0 H hpc hi rA3 (ret := Host.addrOf (k + 699)) (match_rax hr) (by
      intro lf hlf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> trivial) fun lf hlf ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> exact refused_leaves.1 _ (by simp))) fun st5 ⟨⟨lf, hlf, hh5, hi5, hb5⟩, r5⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st.data .rax) (reg st.data .rax)) (BitVec.ofNat 64 0)) = true := hh5.2.1.1
    rw [test32, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact .done _ (.inr (.inr (.inl ⟨hh5.2.2.1, .inl ⟨hh5.2.2.2, (hd hc).later r5⟩⟩)))
  obtain ⟨e1, e2, e3⟩ := rA3_ok
  have he : reg st5.data .r14 = reg st.data .r15 <<< 32 ||| 2#64 := (hh5.1.regs _ _ e3).trans (error_word _)
  exact (finish_refused H ⟨hh5.2.2, (hh5.1.regs _ _ e1).trans (rsp8 rfl), (hh5.1.regs _ _ e2).trans hbx,
    word_kept hh5.1 (r := 0) (b := fb m) (n := 744) rfl (by decide) rA3_off hw,
    hp.keep fun q hq ↦ hb5 q ⟨_, .head _, hq⟩, ht.keep fun q hq ↦ hb5 q ⟨_, .tail _ (.head _), hq⟩, σ1, R, hi5⟩ (.inl ⟨_, he⟩)).mono
    fun _ h ↦ h.from (hr0.trans r5)

/-- **No thread was made**: from `675` to an end. -/
theorem create_refused (H : RefusedHyps k rt Sc σ c P tb T m A e) {v : Nat} {y x : BitVec 64} (hpc : st.pc = Host.addrOf (k + 675))
    (hr : rspOf st.data = fb m + 8#64) (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm y l v x σ1 R st.data)
    (hI : A.Init st.data.dmem (fb m + BitVec.ofNat 64 248)) : Eventually (step1 Host.exe) (RefusedEnd k e st) st := by
  have hi := Refused.of_turn a.turn
  refine Eventually.bind (runs (walk0 H hpc hi rA1 (ret := Host.addrOf (k + 680)) (match0 hr) (by
      intro lf hlf
      obtain rfl := List.mem_singleton.1 hlf
      trivial) fun lf hlf ↦ by
      obtain rfl := List.mem_singleton.1 hlf
      exact refused_leaves.1 _ (by simp))) fun st1 ⟨⟨lf, hlf, hh, hi1, hb1⟩, r1⟩ ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨g1, g2, g3, -⟩ := rA1_ok
  have hI1 : A.Init st1.data.dmem (fb m + BitVec.ofNat 64 248) := A.init_frame _ _ _ hI (attr_bytes hh.1 rfl rA1_off)
  refine Eventually.bind (runs (drop_init H (j := 680) hh.2.2.1 hh.2.2.2 ((hh.1.regs _ _ g1).trans (ptr0_eval _ 0)) ((hh.1.regs _ _ g2).trans a.r12)
    ((hh.1.regs _ _ g3).trans a.rbx) (word_kept hh.1 (r := 0) (b := fb m) (n := 744) rfl (by decide) (rA1_off 24 (by decide)) (a.words (24, t.toNat) (.head _)))
    (a.given.keep hb1) hi1)) fun st2 ⟨⟨b, _, hf2⟩, r2⟩ ↦ ?_
  have hI2 : A.Init st2.data.dmem (fb m + BitVec.ofNat 64 248) := A.init_frame _ _ _ hI1 fun y hy ↦
    hf2 _ (in_sub (o := 248) (n := 56) (fb_noWrap H.pre.rtp) (by decide) (inRange_ofNat hy (Nat.lt_trans hy (by decide))))
  refine Eventually.bind (runs (os_destroy H b hI2)) fun st3 ⟨⟨b3, hd3⟩, r3⟩ ↦ ?_
  have r12 := r1.trans r2
  exact from687 H b3 (fun hc ↦ (hd3 hc).from r12) (r12.trans r3)

/-- **At `703`**, where `pthread_attr_destroy` returned after the second refusal of a stack size: the turn's blocks, all held. -/
private structure HeldAt [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData)
    (p t s f pk nm : BitVec 64) (i l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 703)
  rsp : rspOf st.data = fb m + 8#64
  r12 : reg st.data .r12 = s
  rbx : reg st.data .rbx = pk
  word : WordAt st.data.dmem (fb m + BitVec.ofNat 64 24) 8 t.toNat
  given : Given st.data.dmem p t s f pk nm i l
  held : ∃ σ1 R, Refused rt Sc σ c P tb m σ1 (heldBlks t s f pk nm l) R st.data

/-- **From `700` to `pthread_attr_destroy`'s return.** -/
private theorem twice_destroy (H : RefusedHyps k rt Sc σ c P tb T m A e) {v : Nat} {y x : BitVec 64} (hpc : st.pc = Host.addrOf (k + 700))
    (hr : rspOf st.data = fb m + 8#64) (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm y l v x σ1 R st.data)
    (hI : A.Init st.data.dmem (fb m + BitVec.ofNat 64 248)) :
    Eventually (step1 Host.exe) (fun st' ↦ HeldAt k rt Sc σ c P tb m p t s f pk nm i l st' ∧
      ((reg st'.data .rax).setWidth 32 ≠ 0#32 → DestroyRefused k 703 st st')) st := by
  have hi := Refused.of_turn a.turn
  let env : Env := { Env.ofMachine st.data [(fb m, 744), (gotAddr "pthread_attr_destroy", 8)] (fun _ ↦ 0) (Host.addrOf (k + 703)).toBitVec with
    roRegions := [1] }
  refine Eventually.bind (runs (refused_walk (Us := []) (Rs := [(gotAddr "pthread_attr_destroy", 8)]) H.placed H.pre H.ready hpc hi rB1
    (env := env) rfl rfl (fun r h1 h2 ↦ ro_one (n := 1) h1 h2) nofun .nil (slot_ro H) (slot_match H.slot a.turn hr trivial) (by
      intro lf hlf
      obtain rfl := List.mem_singleton.1 hlf
      trivial) rfl fun lf hlf ↦ by
      obtain rfl := List.mem_singleton.1 hlf
      exact refused_leaves.1 _ (by simp))) fun st1 ⟨⟨lf, hlf, hh, hi1, hso1⟩, r1⟩ ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨g1, g2, g3, g4⟩ := rB1_ok
  refine (destroy_attr H (j := 703) hh.2.2.1 hh.2.2.2 ((hh.1.regs _ _ g1).trans (ptr0_eval env 0)) (hh.1.regs _ _ g2)
    (A.init_frame _ _ _ hI (attr_bytes hh.1 rfl rB1_off)) hi1).mono fun st2 ⟨hpc2, hr2, hs2, hi2, hw2, hb2, hd2⟩ ↦ ?_
  exact ⟨⟨hpc2, hr2, (hs2 .r12 rfl).trans ((hh.1.regs _ _ g4).trans a.r12), (hs2 .rbx rfl).trans ((hh.1.regs _ _ g3).trans a.rbx),
    hw2 _ (word_kept hh.1 (r := 0) (b := fb m) (n := 744) rfl (by decide) (rB1_off 24 (by decide)) (a.words (24, t.toNat) (.head _))),
    a.given.keep fun q hq ↦ (hb2 q hq).trans (hi.blk_same H.pre H.ready hso1 hq not_inBlks_nil), hi2⟩, fun hc ↦ (hd2 hc).from r1⟩

/-- **From `703` to an end.** -/
private theorem from703 (H : RefusedHyps k rt Sc σ c P tb T m A e) {s0 : MachineState} (a : HeldAt k rt Sc σ c P tb m p t s f pk nm i l st)
    (hd : (reg st.data .rax).setWidth 32 ≠ 0#32 → DestroyRefused k 703 s0 st) (hr0 : Runs Host.exe s0 st) :
    Eventually (step1 Host.exe) (RefusedEnd k e s0) st := by
  obtain ⟨σ1, R, hi⟩ := a.held
  refine Eventually.bind (runs (walk0 H a.pc hi rB2 (ret := Host.addrOf (k + 708)) (match_rax a.rsp) (by
      intro lf hlf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> trivial) fun lf hlf ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> exact refused_leaves.1 _ (by simp))) fun st3 ⟨⟨lf, hlf, hh3, hi3, hb3⟩, r3⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st.data .rax) (reg st.data .rax)) (BitVec.ofNat 64 0)) = true := hh3.2.1.1
    rw [test32, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    refine (runs (walk0 H hh3.2.2 hi3 rB4 (ret := Host.addrOf (k + 748)) (match0 ((hh3.1.regs _ _ rB2_rsp).trans (rsp8 rfl))) (by
      intro lf hlf
      obtain rfl := List.mem_singleton.1 hlf
      trivial) fun lf hlf ↦ by
      obtain rfl := List.mem_singleton.1 hlf
      exact refused_leaves.1 _ (by simp))).mono fun st4 ⟨⟨lf, hlf, hh4, _, _⟩, r4⟩ ↦ ?_
    obtain rfl := List.mem_singleton.1 hlf
    exact .inr (.inr (.inl ⟨hh4.2.2.1, .inr ⟨hh4.2.2.2, (hd hc).later (r3.trans r4)⟩⟩))
  obtain ⟨e1, e2, e3⟩ := rB2_ok
  refine Eventually.bind (runs (drop_init H (j := 708) hh3.2.2.1 hh3.2.2.2 ((hh3.1.regs _ _ e1).trans (ptr0_eval _ 0))
    ((hh3.1.regs _ _ e2).trans a.r12) ((hh3.1.regs _ _ e3).trans a.rbx)
    (word_kept hh3.1 (r := 0) (b := fb m) (n := 744) rfl (by decide) rB2_off a.word) (a.given.keep hb3) hi3)) fun st4 ⟨⟨b, _, _⟩, r4⟩ ↦ ?_
  obtain ⟨hpc4, hr4, hbx4, hw4, hp4, ht4, σ4, R4, hi4⟩ := b
  refine Eventually.bind (runs (walk0 H hpc4 hi4 rB3 (ret := 0) (match0 hr4) (by
      intro lf hlf
      obtain rfl := List.mem_singleton.1 hlf
      trivial) fun lf hlf ↦ by
      obtain rfl := List.mem_singleton.1 hlf
      exact refused_leaves.1 _ (by simp))) fun st5 ⟨⟨lf, hlf, hh5, hi5, hb5⟩, r5⟩ ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨u1, u2, u3⟩ := rB3_ok
  exact (finish_refused H ⟨hh5.2.2, (hh5.1.regs _ _ u1).trans (rsp8 rfl), (hh5.1.regs _ _ u2).trans hbx4,
    word_kept hh5.1 (r := 0) (b := fb m) (n := 744) rfl (by decide) rB3_off hw4, hp4.keep fun q hq ↦ hb5 q ⟨_, .head _, hq⟩,
    ht4.keep fun q hq ↦ hb5 q ⟨_, .tail _ (.head _), hq⟩, σ4, R4, hi5⟩ (.inr (hh5.1.regs _ _ u3))).mono
    fun _ h ↦ h.from (((hr0.trans r3).trans r4).trans r5)

/-- **The rounded stack size was refused too**: from `700` to an end. -/
theorem twice_refused (H : RefusedHyps k rt Sc σ c P tb T m A e) {v : Nat} {y x : BitVec 64} (hpc : st.pc = Host.addrOf (k + 700))
    (hr : rspOf st.data = fb m + 8#64) (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm y l v x σ1 R st.data)
    (hI : A.Init st.data.dmem (fb m + BitVec.ofNat 64 248)) : Eventually (step1 Host.exe) (RefusedEnd k e st) st :=
  Eventually.bind (runs (twice_destroy H hpc hr a hI)) fun _ ⟨⟨a2, hd2⟩, r2⟩ ↦ from703 H a2 hd2 r2

end

#guard_axioms create_refused
#guard_axioms twice_refused

end ProverAsm.Runtime.X64.PoolInit
