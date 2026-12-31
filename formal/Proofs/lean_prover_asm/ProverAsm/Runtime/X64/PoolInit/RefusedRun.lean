module

public import ProverAsm.Runtime.X64.PoolInit.RefusedWalks
import ProverAsm.Heavy

/-!
# From a refused thread to a named end (x86-64)

`create_refused` and `twice_refused`: from the two places where the closure of `POOL`'s setup has seen that it gets no thread (`675`, after
`pthread_create`, and `700`, after the second `pthread_attr_setstacksize`), every run comes to a `RefusedEnd`.

The way: `drop_init`, `destroy_attr` in the two orders of the code; `drop_packet` and `drop_thread` from `709`, where the two meet; `print_abort`
from `720`: the message, then `process::abort`. Each drops the last reference, since the start block held the only others.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverAsm.Runtime.Hrk (CallerBytes)
open ProverAsm.Runtime.Eprint ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Pool.ParallelPoolClosure02
open ProverX64V3Clmul.DispKit (Runs BackFrom eventually_runsBy)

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

/-- **At `720`**, all dropped, the error in R14. -/
def PrintAt [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 720) ∧ rspOf st.data = fb m + 8#64 ∧ RefusedError (reg st.data .r14) ∧
    ∃ σ1 R, Refused rt Sc σ c P tb m σ1 [] R st.data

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
  {tbs : Nat → BitVec 64} {m : MachineData} {Bs R : List Topo.Blk} {A : Attrs} {C : BitVec 64 → Prop} {d0 : DataMem}
  {pk t nm s f : BitVec 64} {l : Nat} {st : MachineState}

omit [Host] in
private theorem counter_label : threadIdCounterLabel = counterLabel := rfl

omit [Host] in
private theorem succ_lt_word {x : Nat} (h : x < 2 ^ 64) (h1 : x ≠ 18446744073709551615) : x + 1 < 2 ^ 64 := by omega

/-- A run with the fact that it is one. -/
private theorem runs {Q : MachineState → Prop} (h : Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) (fun st' ↦ Q st' ∧ Runs Host.exe st st') st := eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h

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
private theorem walk0 (H : RefusedHyps k rt Sc σ c P tb T m A e C d0) {j : Nat} (hpc : st.pc = Host.addrOf (k + j))
    (hi : Refused rt Sc σ c P tb m σ1 Bs R st.data) {cuts : List Nat} {S : SState} {lv : List Leaf}
    (hw : run code jumpTargets cuts j S = some lv) {ret : Int64} (hm : Match (env0 st m ret) S st.data)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk (env0 st m ret) k) (hok : ∀ lf ∈ lv, refusedOk [] lf.S.mem = true) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ lf ∈ lv, lf.Holds (env0 st m ret) k st' ∧ Refused rt Sc σ c P tb m σ1 Bs R st'.data ∧
      ∀ q, InBlks Bs q → st'.data.dmem.get? q = st.data.dmem.get? q) st :=
  (refused_walk (Us := []) (Rs := []) H.placed H.pre H.ready hpc hi hw rfl rfl (fun _ _ h ↦ h) nofun .nil nofun hm hret rfl hok).mono
    fun _ ⟨lf, hlf, hh, hi', hso⟩ ↦ ⟨lf, hlf, hh, hi', fun _ hq ↦ hi.blk_same H.pre H.ready hso hq not_inBlks_nil⟩

/-! ## The message -/

/-- **The entry of `__eprint`.** -/
private theorem eprint_entry (H : RefusedHyps k rt Sc σ c P tb T m A e C d0) {d : MachineData} {r : BitVec 64}
    (hi : Refused rt Sc σ c P tb m σ1 [] R d) (hr : rspOf d = fb m) (hdi : reg d .rdi = addrOf refusedTemplateLabel)
    (hsi : reg d .rsi = fb m + BitVec.ofNat 64 248)
    (hw : ∀ x ∈ [(56, r), (248, fb m + BitVec.ofNat 64 48), (256, addrOf numberFmtLabel), (264, fb m + BitVec.ofNat 64 56), (272, addrOf errorFmtLabel)],
      WordAt d.dmem (fb m + BitVec.ofNat 64 x.1) 8 x.2.toNat) (hid : ¬ WordAt d.dmem (addrOf threadIdCounterLabel) 8 18446744073709551615) :
    EprintPre rt Sc σ1 tb (refusedMessage C d0 (fb m) r) d := by
  have h := H.pre
  have hq := H.ready
  have hcs := fun q ↦ call_stack_sub h hr (q := q)
  have hmine : ∀ r ∈ eprintStatics tb, ∀ q, InRange r.1 r.2 q → (d.dmem.get? q).isSome ∧ ¬ σ1.own q ∧ ¬ scratchRet d Sc q := fun r hr q hin ↦
    have h1 := hq.mine hr hin
    ⟨(hi.mine h1.1 h1.2.1).1, (hi.mine h1.1 h1.2.1).2, fun hc ↦ h1.2.2 (hcs q hc)⟩
  have hstat : ∀ r ∈ eprintStatics tb, CallerBytes σ1 Sc d r.1 r.2 := fun r hr ↦ by
    have h1 := (hq.statics r hr).2.1
    have hin : ∀ i < r.2, InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := fun i hi ↦ inRange_ofNat hi (by
      have h2 : r.1.toNat + r.2 ≤ 2 ^ 64 := h1
      omega)
    exact ⟨fun i hi' ↦ (hmine r hr _ (hin i hi')).1, h1, fun i hi' ↦ (hmine r hr _ (hin i hi')).2⟩
  have hro : ∀ {r : BitVec 64 × Nat}, ReadOnly Sc σ c P tb m r → ∀ q, InRange r.1 r.2 q →
      (d.dmem.get? q).isSome ∧ ¬ σ1.own q ∧ ¬ scratchRet d Sc q := fun hr q hin ↦
    have h1 := hr.2.2.2 q hin
    have h2 := hi.mine (mapped_inRange hr.2.2.1 hin) fun ho ↦ h1.1 (.inl (.inr (.inr (.inl ho))))
    ⟨h2.1, h2.2, fun hc ↦ h1.2 (hcs q hc)⟩
  have hfoot : ∀ {o n : Nat}, 48 ≤ o → o + n ≤ 744 → 0 < n → ∀ q, InRange (fb m + BitVec.ofNat 64 o) n q → Unwritten σ1 Sc (eprintStatics tb) d q :=
    fun ho hn h0 q hin ↦ by
      have hs := fb_sr h.rtp hn (by omega) hin
      have h1 := stack_mine h.rtp hs
      have h2 := hi.mine h1.1 h1.2
      refine ⟨h2.1, h2.2, fun hc ↦ ?_, fun ⟨r, hr, hc⟩ ↦ (hq.mine hr hc).2.2 hs⟩
      have h3 := (call_stack h hr).1 hc
      have h4 := (fb_in h.rtp hn (by omega)).1 hin
      omega
  have hC : ∀ q, C q → d.dmem.get? q = d0.get? q ∧ Unwritten σ1 Sc (eprintStatics tb) d q := fun q hc ↦ by
    obtain ⟨c1, c2, c3, c4, c5⟩ := H.const q hc
    have h1 : ¬ VR Sc σ c P tb m q := fun hv ↦ hv.elim c2 fun hv ↦ c4 ⟨_, os_static, hv⟩
    have h2 := hi.mine c1 fun ho ↦ c2 (.inl (.inr (.inr (.inl ho))))
    exact ⟨(hi.keep c1 h1).trans c5, h2.1, h2.2, fun hs ↦ c3 (hcs q hs), c4⟩
  -- `stderr` is as at the entry
  have hsin : (addrOf stderrLabel, 24) ∈ eprintStatics tb := by simp [eprintStatics]
  have hse : ∀ q, InRange (addrOf stderrLabel) 24 q → d.dmem.get? q = m.dmem.get? q := fun q hin ↦
    hi.keep (hq.mine hsin hin).1 fun hv ↦ hv.elim (hq.alone q hin) fun hv ↦ by
      have h1 := hq.apart
      have h2 := (List.pairwise_cons.1 h1).1 (addrOf hrkOsFunctions, 8) (by simp)
      exact off_of_apart h2 (hq.statics _ hsin).2.1 (hq.statics _ os_static).2.1 hv hin
  have hf := hq.free
  have hfree : StderrFree d.dmem :=
    ⟨word_blk0 (n := 24) (by decide) (by decide) hse hf.owner, word_blk (o := 8) (n := 24) (by decide) (by decide) hse hf.futex,
      word_blk (o := 12) (n := 24) (by decide) (by decide) hse hf.count, word_blk (o := 16) (n := 24) (by decide) (by decide) hse hf.borrow⟩
  have hidx : CallerBytes σ1 Sc d (addrOf idIndexLabel) 16 ∧ WordAt d.dmem (addrOf idIndexLabel + 8#64) 8 0 := by
    have hin : ∀ j < 16, InRange (addrOf idIndexLabel) 16 (addrOf idIndexLabel + BitVec.ofNat 64 j) := fun j hj ↦
      inRange_ofNat hj (Nat.lt_trans hj (by decide))
    refine ⟨⟨fun j hj ↦ (hro hq.index.1 _ (hin j hj)).1, hq.index.1.2.1, fun j hj ↦ (hro hq.index.1 _ (hin j hj)).2⟩, ?_⟩
    exact hq.index.2.of_agree fun j hj ↦ hi.ro_keep hq.index.1 hq.indexOff (in_sub (o := 8) (n := 8) hq.index.1.2.1 (show 8 + 8 ≤ 16 by decide)
      (inRange_ofNat hj (Nat.lt_trans hj (by decide))))
  have hwords : ∀ w ∈ writerWords, WordAt d.dmem w.1 8 w.2.toNat ∧ ∀ i < 8, Unwritten σ1 Sc (eprintStatics tb) d (w.1 + BitVec.ofNat 64 i) := by
    intro x hx
    obtain ⟨x1, x2, x3⟩ := hq.words x hx
    refine ⟨hi.ro_word x1 (fun q h1 h2 ↦ x3 q h1 ⟨_, os_static, h2⟩) x2, fun j hj ↦ ?_⟩
    have hin := inRange_ofNat (a := x.1) hj (Nat.lt_trans hj (by decide))
    have h1 := hro x1 _ hin
    exact ⟨h1.1, h1.2.1, h1.2.2, x3 _ hin⟩
  have hids : ¬ WordAt d.dmem (addrOf threadIdCounterLabel) 8 18446744073709551615 → wordOf d.dmem (addrOf counterLabel) 8 + 1 < 2 ^ 64 := by
    intro hid
    have hm : (addrOf counterLabel, 8) ∈ eprintStatics tb := by simp [eprintStatics]
    have h1 : wordOf d.dmem (addrOf counterLabel) 8 < 2 ^ 64 := lt_two64 (Nat.le_refl 8) (wordOf_lt_pow _ _ _)
    rw [counter_label] at hid
    have h2 := (hstat _ hm).1
    exact succ_lt_word h1 fun hc ↦ hid ⟨h2, hc⟩
  have hmsg : (refusedMessage C d0 (fb m) r).Is d.dmem := by
    refine ⟨fun q hq ↦ (hC q hq).1, ⟨wordOf d.dmem (fb m + BitVec.ofNat 64 48) 8, fun j hj ↦ ?_, rfl⟩, hw (56, r) (.head _), hw (248, _) (.tail _ (.head _)),
      hw (256, _) (.tail _ (.tail _ (.head _))), hw (264, _) (.tail _ (.tail _ (.tail _ (.head _)))), hw (272, _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩
    exact (hfoot (o := 48) (n := 8) (by decide) (by decide) (by decide) _ (inRange_ofNat hj (Nat.lt_trans hj (by decide)))).1
  refine ⟨(hi.entry (take := []) h hq hr).1, hdi, hsi, hfree, fun _ ↦ hids hid, ⟨hstat, hq.apart, fun r hr ↦ (hq.statics r hr).2.2⟩, hidx,
    ⟨hwords, hmsg, fun q hq ↦ ?_⟩⟩
  rcases hq with hq | hq | hq
  · exact (hC q hq).2
  · exact hfoot (by decide) (by decide) (by decide) q hq
  · exact hfoot (by decide) (by decide) (by decide) q hq

/-- **From `720` to an end**: the message, and `process::abort`. -/
private theorem print_abort (H : RefusedHyps k rt Sc σ c P tb T m A e C d0) (a : PrintAt k rt Sc σ c P tb m st) :
    Eventually (step1 Host.exe) (RefusedEnd k e st) st := by
  obtain ⟨hpc, hr, herr, σ1, R, hi⟩ := a
  have h := H.pre
  refine Eventually.bind (runs (walk0 H hpc hi rC3 (ret := Host.addrOf (k + 733)) (match0 hr) (by
      intro lf hlf
      obtain rfl := List.mem_singleton.1 hlf
      trivial) fun lf hlf ↦ by
      obtain rfl := List.mem_singleton.1 hlf
      exact refused_leaves.1 _ (by simp))) fun st1 ⟨⟨lf, hlf, hh, hi1, _⟩, hr1⟩ ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨g1, g2, g3⟩ := rC3_ok
  have hrs : rspOf st1.data = fb m := (hh.1.regs _ _ g1).trans (ptr0_eval _ 0)
  by_cases hid : WordAt st1.data.dmem (addrOf threadIdCounterLabel) 8 18446744073709551615
  · exact .done _ (.inr (.inr (.inr ⟨hh.2.2.1, hh.2.2.2, hid⟩)))
  have hw : ∀ x ∈ [(56, reg st.data .r14), (248, fb m + BitVec.ofNat 64 48), (256, addrOf numberFmtLabel), (264, fb m + BitVec.ofNat 64 56),
      (272, addrOf errorFmtLabel)], WordAt st1.data.dmem (fb m + BitVec.ofNat 64 x.1) 8 x.2.toNat := by
    have key : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (o, v) ∈ [(56, Sym.reg .r14), (248, .ptr 0 48), (256, .label numberFmtLabel),
        (264, .ptr 0 56), (272, .label errorFmtLabel)] → o + 8 ≤ 744 → v.eval (env0 st m (Host.addrOf (k + 733))) = y →
        WordAt st1.data.dmem (fb m + BitVec.ofNat 64 o) 8 y.toNat := fun hx ho hv ↦
      wordAt_leaf hh.1 (r := 0) (b := fb m) (n := 744) rfl ho (by decide) (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))
        (hv.trans (ofNat_toNat64 _).symm) (rC3_mem _ hx)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact key (o := 56) (v := .reg .r14) (.head _) (by decide) rfl
    · exact key (o := 248) (v := .ptr 0 48) (.tail _ (.head _)) (by decide) rfl
    · exact key (o := 256) (v := .label numberFmtLabel) (.tail _ (.tail _ (.head _))) (by decide) rfl
    · exact key (o := 264) (v := .ptr 0 56) (.tail _ (.tail _ (.tail _ (.head _)))) (by decide) rfl
    · exact key (o := 272) (v := .label errorFmtLabel) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide) rfl
  have hpre := eprint_entry H hi1 hrs (hh.1.regs _ _ g2) (hh.1.regs _ _ g3) hw hid
  have hst1 : st1 = ⟨st1.data, Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel⟩ := by
    rw [← show st1.pc = _ from hh.2.2.1]
  rw [hst1]
  refine Eventually.bind (H.eprint _ _ σ1 _ herr hpre) fun st2 h2 ↦ ?_
  rcases h2 with ⟨⟨hpc2, hr2⟩, ⟨σ2, hp2, hng, hl2, hhk⟩, hdf2, -⟩ | h2
  swap
  · rw [← hst1] at h2
    exact .done _ (RefusedEnd.from hr1 (.inr (.inl h2)))
  have hmap : Mapped st2.data.dmem (fb m) 744 := fun j hj ↦ by
    have hs := stack_mine h.rtp (fb_sr0 h.rtp (inRange_ofNat hj (Nat.lt_trans hj (by decide))))
    have h3 := hi1.mine hs.1 hs.2
    exact hp2.1.2 _ (fun hc ↦ hc.elim h3.2 id) h3.1
  have hwf : (env0 st2 m (Host.addrOf (k + 734))).WFRo := by
    refine wfro_split (W := [(fb m, 744)]) (R := []) rfl (fun _ _ h ↦ h) (fun x hx ↦ ?_) (List.pairwise_singleton _ _) nofun
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨fb_noWrap h.rtp, hmap⟩
  refine (walk_df H.placed rC4 hwf (fun lf hlf ↦ ?_) (hpc2.trans hh.2.2.2) (match0 (hr2.trans (congrArg (· + 8#64) hrs)))).mono
    fun st3 ⟨lf, hlf, hh3, _⟩ ↦ ?_
  · obtain rfl := List.mem_singleton.1 hlf
    trivial
  · obtain rfl := List.mem_singleton.1 hlf
    exact .inl hh3.2.2

end

end ProverAsm.Runtime.X64.PoolInit
