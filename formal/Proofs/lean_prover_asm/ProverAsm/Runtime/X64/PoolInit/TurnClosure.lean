module

public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Runtime.X64.PoolInit.TurnPacket
import ProverAsm.Runtime.X64.StopSite

/-!
# A turn's boxed closure (x86-64)

`to_closure`: from `malloc(48)`'s return with the packet at `pk` (directive `377`) to `malloc(64)`'s return (directive
`422`) with the closure's block: the packet written, its strong count `2` (the turn's reference and the thread's), the
closure's image in the frame (`closWords`).

`alloc_stop`: a failed allocation of the turn ends at `handle_alloc_error`.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

@[expose] public section

/-- The frame's words at `422`: the `Thread`, the stack size `v`, the closure's image from `56`: no hook, the `Pool`, the
thread's number, the packet. -/
def closWords (t p pk : BitVec 64) (v i : Nat) : List (Nat × Nat) :=
  [(24, t.toNat), (168, v), (56, 0), (64, 8), (72, 0), (80, 0), (88, p.toNat), (96, i), (112, pk.toNat)]

/-- **The packet** at `pk`: two references, the weak count `1`, no scope, no result. -/
def PacketAt (d : DataMem) (pk : BitVec 64) : Prop :=
  WordAt d pk 8 2 ∧ WordAt d (pk + 8#64) 8 1 ∧ WordAt d (pk + 16#64) 8 0 ∧ WordAt d (pk + 24#64) 8 0

end

public section

theorem PacketAt.keep {d d' : DataMem} {pk : BitVec 64} (h : PacketAt d pk)
    (he : ∀ q, InRange pk 48 q → d'.get? q = d.get? q) : PacketAt d' pk := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨word_blk0 (n := 48) (by decide) (by decide) he h0, word_blk (o := 8) (n := 48) (by decide) (by decide) he h1,
    word_blk (o := 16) (n := 48) (by decide) (by decide) he h2, word_blk (o := 24) (n := 48) (by decide) (by decide) he h3⟩

/-- A byte of one of two ranges that are apart is not in the other. -/
theorem off_of_apart {a b q : BitVec 64} {n l : Nat} (h : Apart a n b l) (ha : NoWrap a n) (hb : NoWrap b l)
    (hq : InRange b l q) : ¬ InRange a n q := fun hq' ↦ by
  have h1 := (Sym.inRange_iff ha).1 hq'
  have h2 := (Sym.inRange_iff hb).1 hq
  unfold Apart at h
  omega

/-- A word is below `256 ^ n`. -/
theorem wordAt_lt {d : DataMem} {a : BitVec 64} {n x : Nat} (h : WordAt d a n x) : x < 256 ^ n := by
  rw [← h.2]
  exact wordOf_lt_pow _ _ _

section Run

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp t e pk : BitVec 64} {off T i v : Nat}
  {tbs : Nat → BitVec 64} {m : MachineData} {N R Bs : List Topo.Blk}
  {E : MachineState → Prop}

/-- **A failed allocation of the turn**: from directive `j` with RAX `0` to the call of `handle_alloc_error` at `js`. -/
theorem alloc_stop (hp : NativeRustcX64.Placed code k) (h : RtPre rt (Sc + 736) σ m) {j js j' : Nat} {Sf : SState} {lf : Leaf}
    (hw : run code jumpTargets [js] j failS = some [⟨[], Sf, .at js⟩]) (hrsp : Sf.reg .rsp = some (.ptr 0 8))
    (hs : run code jumpTargets [] js stopS = some [lf]) (hl : lf.stop = .call handleAllocErrorLabel j')
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) (hr : rspOf st.data = fb m + 8#64)
    (hax : reg st.data .rax = 0) (hk : KeptOff σ.own m.dmem st.data.dmem) (href : Host.refuses) : Eventually (step1 Host.exe) AllocStop st := by
  have hwf := frame_wf h hk 0
  refine walk_cases hp hw hwf (by
    intro lf hlf
    simp only [List.mem_singleton] at hlf
    subst hlf; trivial) hpc ?_ fun lf hlf st' hh ↦ ?_
  · refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, hax, trivial⟩ trivial trivial trivial
    exact hr.trans (rsp8 rfl).symm
  · simp only [List.mem_singleton] at hlf
    subst hlf
    exact alloc_at hp h hs hl hh.2.2 ((hh.1.regs _ _ hrsp).trans (rsp8 rfl)) (fun q ho hq ↦ hh.1.kept_ro hwf q (hk q ho hq)) href

/-- **From the packet's block to the closure's block.** The `Thread` and std's statics are as they were. -/
theorem to_closure (hp : NativeRustcX64.Placed code k) (hA : ∀ st, AllocStop st → E st) (hmal : MallocSpec rt Sc) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 377))
    (hr : rspOf st.data = fb m + 8#64) (h13 : reg st.data .r13 = BitVec.ofNat 64 (i + 1))
    (h14 : reg st.data .r14 = fb m + BitVec.ofNat 64 248) (h15 : reg st.data .r15 = t) (hbp : reg st.data .rbp = e)
    (hax : reg st.data .rax = pk) (hw : FrameWords m st.data (packWords t v i))
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs ((pk, 48) :: (t, 48) :: N) R st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ E st' ∨ (st'.pc = Host.addrOf (k + 422) ∧
      rspOf st'.data = fb m + 8#64 ∧ reg st'.data .r14 = e ∧ reg st'.data .r15 = t ∧ reg st'.data .rbx = pk ∧
      reg st'.data .rbp = BitVec.ofNat 64 (i + 1) ∧ FrameWords m st'.data (closWords t p pk v i) ∧
      PacketAt st'.data.dmem pk ∧
      (∀ q, InBlks ((t, 48) :: N) q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ q, InStatics (spawnStatics tb) q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∃ σ2 R', (reg st'.data .rax = 0 ∧
          TurnAt rt Sc σ c P tb off T m p wp i σ2 tbs ((pk, 48) :: (t, 48) :: N) R' st'.data) ∨
        (reg st'.data .rax ≠ 0 ∧ TurnAt rt Sc σ c P tb off T m p wp i σ2 tbs
          ((reg st'.data .rax, 64) :: (pk, 48) :: (t, 48) :: N) R' st'.data))) st := by
  have hsym : "malloc" ∈ runtimeSyms := by decide
  have hro := readOnly_got h hs hsym
  have hgot := (h.rtp.2.2.2.2.1.1 _ hsym).1
  let env : Env := { Env.ofMachine st.data [(fb m, 744), (pk, 48), (gotAddr "malloc", 8)]
    (fun j ↦ if j = 0 then p else BitVec.ofNat 64 i) (Host.addrOf (k + 422)).toBitVec with roRegions := [2] }
  have hU : ∀ b ∈ [(pk, 48)], b ∈ (pk, 48) :: (t, 48) :: N := fun b hb ↦ List.mem_cons.2 (.inl (List.mem_singleton.1 hb))
  have hwf : env.WFRo := hi.wf h (Us := [(pk, 48)]) (Rs := [(gotAddr "malloc", 8)]) rfl rfl
    (fun r h1 h2 ↦ ro_one (n := 2) h1 h2) (fun b hb ↦ ⟨hU b hb, by
      rw [List.mem_singleton] at hb; subst hb; exact show 0 < 48 by decide⟩) (List.pairwise_singleton _ _) fun r hr ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact hro
  have hm : Match env closS st.data := by
    have hb : Match env (initRo [2] [744, 48, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.r14, .ptr 0 248)]
        [(gotLabel "malloc", 2)]) st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, hax.trans (ptr0_eval env 1).symm, h14, trivial⟩
        ⟨rfl, trivial⟩ trivial trivial
      exact hr.trans (rsp8 rfl).symm
    refine (((((((((((hb.withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes
      ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes
      ?_).withKnownBytes ?_)
    · exact known_word (x := (Kraken.label! "malloc").toBitVec.toNat) (wz (hi.ro_word hro hgot)) (by decide)
        (ofNat_toNat64 _).symm
    · exact known_word (x := 1) (hw (248, 1) (by simp [packWords])) (by decide) rfl
    · exact known_word (x := 1) (hw (256, 1) (by simp [packWords])) (by decide) rfl
    · exact known_word (x := 0) (hw (264, 0) (by simp [packWords])) (by decide) rfl
    · exact known_word (x := 0) (hw (272, 0) (by simp [packWords])) (by decide) rfl
    · exact known_word (x := 0) (hw (192, 0) (by simp [packWords])) (by decide) rfl
    · exact known_word (x := 8) (hw (200, 8) (by simp [packWords])) (by decide) rfl
    · exact known_word (x := 0) (hw (208, 0) (by simp [packWords])) (by decide) rfl
    · exact known_word (x := 0) (hw (216, 0) (by simp [packWords])) (by decide) rfl
    · exact known_word (x := p.toNat) hi.w136 (by decide) (ofNat_toNat64 p).symm
    · exact known_word (x := i) (hw (184, i) (by simp [packWords])) (by decide) rfl
  refine Eventually.bind (walk_df hp wA2 hwf (by
    intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) hpc hm) fun st1 ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact (alloc_at hp h.rtp s631 (j' := 635) rfl hh.2.2
      ((hh.1.regs _ _ wA2_rsp).trans (rsp8 rfl)) fun q ho hq ↦ hh.1.kept_ro hwf q (hi.fr.off q ho hq)).mono fun _ h ↦ .inl (hA _ h)
  have hm1 : Match env wA2.S1 st1.data := hh.1
  have hdf1 : st1.data.df = false := hdf.trans hi.df
  have ht1 := hi.walk h hs hwf (Us := [(pk, 48)]) (Rs := [(gotAddr "malloc", 8)]) rfl rfl hU hm1 rfl wA2_ok hdf1
  have hso := walk_same h hwf (Us := [(pk, 48)]) (Rs := [(gotAddr "malloc", 8)]) rfl rfl hm1 rfl wA2_ok
  have hb0 : env.regions[0]? = some (fb m, 744) := rfl
  have hb1 : env.regions[1]? = some (pk, 48) := rfl
  obtain ⟨hrsp, hrdi, hrbx, hrbp, hr14, hr15⟩ := wA2_regs
  have hret : retOf st1.data = Host.addrOf (k + 422) := hh.2.2.2
  have kept : ∀ o ∈ [24, 168], ∀ {x : Nat}, o + 8 ≤ 744 → WordAt st.data.dmem (fb m + BitVec.ofNat 64 o) 8 x →
      WordAt st1.data.dmem (fb m + BitVec.ofNat 64 o) 8 x := fun o ho {x} hle hx ↦
    word_kept hm1 hb0 hle (wA2_free o ho) hx
  have hw1 : FrameWords m st1.data (closWords t p pk v i) := by
    have hi64 : i < 256 ^ 8 := wordAt_lt (hw (184, i) (by simp [packWords]))
    intro x hx
    simp only [closWords, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kept 24 (by decide) (by decide) (hw (24, t.toNat) (by simp [packWords]))
    · exact kept 168 (by decide) (by decide) (hw (168, v) (by simp [packWords]))
    · exact wordAt_leaf hm1 (v := .lit 0) hb0 (by decide) (by decide) (by decide) rfl (wA2_words (56, .lit 0) (by simp))
    · exact wordAt_leaf hm1 (v := .lit 8) hb0 (by decide) (by decide) (by decide) rfl (wA2_words (64, .lit 8) (by simp))
    · exact wordAt_leaf hm1 (v := .lit 0) hb0 (by decide) (by decide) (by decide) rfl (wA2_words (72, .lit 0) (by simp))
    · exact wordAt_leaf hm1 (v := .lit 0) hb0 (by decide) (by decide) (by decide) rfl (wA2_words (80, .lit 0) (by simp))
    · exact wordAt_leaf hm1 (o := 88) (v := .var 0) hb0 (by decide) (by decide) p.isLt (ofNat_toNat64 p).symm
        (wA2_words (88, .var 0) (by simp))
    · exact wordAt_leaf hm1 (o := 96) (v := .var 1) hb0 (by decide) (by decide) hi64 rfl (wA2_words (96, .var 1) (by simp))
    · exact wordAt_leaf hm1 (o := 112) (v := .ptr 1 0) hb0 (by decide) (by decide) pk.isLt
        ((ptr0_eval env 1).trans (ofNat_toNat64 pk).symm) (wA2_words (112, .ptr 1 0) (by simp))
  have hpk : PacketAt st1.data.dmem pk := by
    refine ⟨?_, wordAt_leaf hm1 (o := 8) (v := .lit 1) hb1 (by decide) (by decide) (by decide) rfl
        (wA2_packet (8, .lit 1) (by simp)),
      wordAt_leaf hm1 (o := 16) (v := .lit 0) hb1 (by decide) (by decide) (by decide) rfl (wA2_packet (16, .lit 0) (by simp)),
      wordAt_leaf hm1 (o := 24) (v := .lit 0) hb1 (by decide) (by decide) (by decide) rfl (wA2_packet (24, .lit 0) (by simp))⟩
    have := wordAt_leaf hm1 (r := 1) (o := 0) (w := 8) (x := 2) (v := .lit 2) hb1 (by decide) (by decide) (by decide) rfl
      wA2_pack
    rwa [BitVec.add_zero] at this
  -- the packet and the turn's other blocks are apart
  have hap := (List.pairwise_cons.1 hi.apart).1
  refine (turn_malloc hmal h hs (N := 64) (by decide) (by decide) hh.2.2.1 ht1
    ((hm1.regs _ _ hrsp).trans (ptr0_eval env 0)) (hm1.regs _ _ hrdi)).mono
    fun st2 ⟨hpc2, hr2, hsv, hfk, hbk, hsk, σ2, R', hal⟩ ↦ .inr ?_
  refine ⟨hpc2.trans hret, hr2, (hsv .r14 rfl).trans ((hm1.regs _ _ hr14).trans hbp),
    (hsv .r15 rfl).trans ((hm1.regs _ _ hr15).trans h15), (hsv .rbx rfl).trans ((hm1.regs _ _ hrbx).trans
      (ptr0_eval env 1)), (hsv .rbp rfl).trans ((hm1.regs _ _ hrbp).trans h13), hw1.keep (by simp [closWords]) hfk,
    hpk.keep fun q hq ↦ hbk q ⟨(pk, 48), List.mem_cons_self, hq⟩,
    fun q ⟨b, hb, hq⟩ ↦ (hbk q ⟨b, List.mem_cons_of_mem _ hb, hq⟩).trans
      (hi.blk_same h hs hso ⟨b, List.mem_cons_of_mem _ hb, hq⟩ fun hq' ↦ off_of_apart (hap b hb)
        (hi.sized List.mem_cons_self).2 (hi.sized (List.mem_cons_of_mem _ hb)).2 hq (inBlks_single.mp hq')),
    fun q hq ↦ (hsk q hq).trans (hi.std_same h hs hso hU hq), σ2, R', hal⟩

end Run

end

#guard_axioms alloc_stop
#guard_axioms to_closure

end ProverAsm.Runtime.X64.PoolInit
