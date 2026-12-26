module

public import ProverAsm.Runtime.X64.PoolInit.TurnBlocksWalks

/-!
# A turn's join packet (x86-64)

`to_packet`: from the end of the hooks' part (directive `339`), where the turn holds the new thread's `Thread` at `t`, to
`malloc(48)`'s return (directive `377`) with the packet's block, the frame holding the images the code copies next
(`packWords`); or the allocation failed and the machine stops.

`FrameWords`: a list of words of the closure's frame.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverX64V3Clmul (walk_df)
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

@[expose] public section

/-- The words `L` of the closure's frame: an offset and a value each. -/
def FrameWords (m d : MachineData) (L : List (Nat × Nat)) : Prop :=
  ∀ x ∈ L, WordAt d.dmem (fb m + BitVec.ofNat 64 x.1) 8 x.2

/-- The words at `377`: the `Thread` at `24`, the stack size `v` at `168`, the thread's number at `184`, an empty hook
list from `192`, the packet's image from `248`. -/
def packWords (t : BitVec 64) (v i : Nat) : List (Nat × Nat) :=
  [(24, t.toNat), (168, v), (184, i), (192, 0), (200, 8), (208, 0), (216, 0), (248, 1), (256, 1), (264, 0), (272, 0)]

/-- **After the hooks' part** (directive `339`) of the turn that starts thread `i`: the turn holds the `Thread` at `t`,
its strong count `1`; `v` is the stack size, `e` the count of performance cores. -/
structure AtPacket [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat)
    (m : MachineData) (p wp : BitVec 64) (i : Nat) (σ1 : RtState) (tbs : Nat → BitVec 64) (t e : BitVec 64) (v : Nat)
    (N R : List Topo.Blk) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 339)
  rsp : rspOf st.data = fb m + 8#64
  r14 : reg st.data .r14 = fb m + BitVec.ofNat 64 248
  r15 : reg st.data .r15 = t
  rbx : reg st.data .rbx = 8#64
  rbp : reg st.data .rbp = e
  words : FrameWords m st.data [(24, t.toNat), (168, v), (176, i + 1), (184, i)]
  turn : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs ((t, 48) :: N) R st.data

end

public section

/-- A frame's words where the frame agrees. -/
theorem FrameWords.keep {m d d' : MachineData} {L : List (Nat × Nat)} (h : FrameWords m d L)
    (hL : ∀ x ∈ L, x.1 + 8 ≤ 744) (he : ∀ q, InRange (fb m) 744 q → d'.dmem.get? q = d.dmem.get? q) :
    FrameWords m d' L := fun x hx ↦ (h x hx).of_agree fun t ht ↦ he _ (by
  have := hL x hx
  rw [addr_add]
  exact inRange_ofNat (by omega) (by omega))

/-- The one read-only region is the last. -/
theorem ro_one {n r : Nat} (h1 : r ∉ [n]) (h2 : r < n + 1) : r < n := by
  rw [List.mem_singleton] at h1
  omega

section Run

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp t e : BitVec 64} {off T i v : Nat}
  {tbs : Nat → BitVec 64} {m : MachineData} {N R : List Topo.Blk}

/-- **From the end of the hooks' part to `malloc(48)`'s return** with the packet's block. The `Thread` and std's statics
are as they were. -/
theorem to_packet (hp : Placed code k) (hdk : DfKept) (hmal : MallocSpec rt Sc) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) {st : MachineState}
    (a : AtPacket k rt Sc σ c P tb off T m p wp i σ1 tbs t e v N R st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 377) ∧ rspOf st'.data = fb m + 8#64 ∧
      reg st'.data .r13 = BitVec.ofNat 64 (i + 1) ∧ reg st'.data .r14 = fb m + BitVec.ofNat 64 248 ∧
      reg st'.data .r15 = t ∧ reg st'.data .rbp = e ∧ FrameWords m st'.data (packWords t v i) ∧
      (∀ q, InBlks ((t, 48) :: N) q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ q, StdStatic tb q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∃ σ2 R', (reg st'.data .rax = 0 ∧ TurnAt rt Sc σ c P tb off T m p wp i σ2 tbs ((t, 48) :: N) R' st'.data) ∨
        (reg st'.data .rax ≠ 0 ∧
          TurnAt rt Sc σ c P tb off T m p wp i σ2 tbs ((reg st'.data .rax, 48) :: (t, 48) :: N) R' st'.data)) st := by
  have hsym : "malloc" ∈ runtimeSyms := by decide
  have hro := readOnly_got h hs hsym
  have hgot := (h.rtp.2.2.2.2.1.1 _ hsym).1
  let env : Env := { Env.ofMachine st.data [(fb m, 744), (gotAddr "malloc", 8)] (fun _ ↦ BitVec.ofNat 64 (i + 1))
    (Host.addrOf (k + 377)).toBitVec with roRegions := [1] }
  have hwf : env.WFRo := a.turn.wf h (Us := []) (Rs := [(gotAddr "malloc", 8)]) rfl rfl
    (fun r h1 h2 ↦ ro_one (n := 1) h1 h2) (fun _ hb ↦ absurd hb List.not_mem_nil) .nil fun r hr ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact hro
  have hm : Match env packS st.data := by
    have hb : Match env (initRo [1] [744, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 0 248)] [(gotLabel "malloc", 1)]) st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, a.r14, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
      exact a.rsp.trans (rsp8 rfl).symm
    refine (hb.withKnownBytes ?_).withKnownBytes ?_
    · exact known_word (x := (Kraken.label! "malloc").toBitVec.toNat) (wz (a.turn.ro_word hro hgot)) (by decide)
        (ofNat_toNat64 _).symm
    · exact known_word (x := i + 1) (a.words (176, i + 1) (by simp)) (by decide) rfl
  refine Eventually.bind (walk_df hp hdk wA1 hwf (by
    intro lf hlf
    simp only [List.mem_singleton] at hlf
    subst hlf; rfl) a.pc hm) fun st1 ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  have hm1 : Match env wA1.S0 st1.data := hh.1
  have hdf1 : st1.data.df = false := hdf.trans a.turn.df
  have ht1 := a.turn.walk h hs hwf (Us := []) (Rs := [(gotAddr "malloc", 8)]) rfl rfl
    (fun _ hb ↦ absurd hb List.not_mem_nil) hm1 rfl wA1_ok hdf1
  have hso := walk_same h hwf (Us := []) (Rs := [(gotAddr "malloc", 8)]) rfl rfl hm1 rfl wA1_ok
  have hb0 : env.regions[0]? = some (fb m, 744) := rfl
  obtain ⟨hrsp, hrdi, hr13, hr14⟩ := wA1_regs
  have hret : retOf st1.data = Host.addrOf (k + 377) := hh.2.2.2
  -- the frame's words at the call
  have kept : ∀ o ∈ [24, 168, 184], ∀ {x : Nat}, o + 8 ≤ 744 → WordAt st.data.dmem (fb m + BitVec.ofNat 64 o) 8 x →
      WordAt st1.data.dmem (fb m + BitVec.ofNat 64 o) 8 x := fun o ho {x} hle hw ↦
    word_kept hm1 hb0 hle (wA1_free o ho) hw
  have lit : ∀ x ∈ [(192, 0), (208, 0), (216, 0), (248, 1), (256, 1), (264, 0), (272, 0)], x.1 + 8 ≤ 744 →
      x.2 < 256 ^ 8 → WordAt st1.data.dmem (fb m + BitVec.ofNat 64 x.1) 8 x.2 := fun x hx h1 h2 ↦
    wordAt_leaf hm1 (v := .lit x.2) hb0 h1 (by decide) h2 rfl (wA1_lits x hx)
  have hw : FrameWords m st1.data (packWords t v i) := by
    intro x hx
    simp only [packWords, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kept 24 (by decide) (by decide) (a.words (24, t.toNat) (by simp))
    · exact kept 168 (by decide) (by decide) (a.words (168, v) (by simp))
    · exact kept 184 (by decide) (by decide) (a.words (184, i) (by simp))
    · exact lit (192, 0) (by decide) (by decide) (by decide)
    · exact wordAt_leaf hm1 (v := .reg .rbx) hb0 (by decide) (by decide) (by decide) a.rbx wA1_rbx
    · exact lit (208, 0) (by decide) (by decide) (by decide)
    · exact lit (216, 0) (by decide) (by decide) (by decide)
    · exact lit (248, 1) (by decide) (by decide) (by decide)
    · exact lit (256, 1) (by decide) (by decide) (by decide)
    · exact lit (264, 0) (by decide) (by decide) (by decide)
    · exact lit (272, 0) (by decide) (by decide) (by decide)
  refine (turn_malloc hmal h hs (N := 48) (by decide) (by decide) hh.2.2.1 ht1
    ((hm1.regs _ _ hrsp).trans (ptr0_eval env 0)) (hm1.regs _ _ hrdi)).mono
    fun st2 ⟨hpc2, hr2, hsv, hfk, hbk, hsk, σ2, R', hal⟩ ↦ ?_
  refine ⟨hpc2.trans hret, hr2, (hsv .r13 rfl).trans (hm1.regs _ _ hr13), (hsv .r14 rfl).trans (hm1.regs _ _ hr14),
    (hsv .r15 rfl).trans ((hm1.regs _ _ wA1_more.1).trans a.r15),
    (hsv .rbp rfl).trans ((hm1.regs _ _ wA1_more.2).trans a.rbp), hw.keep (by simp [packWords]) hfk,
    fun q hq ↦ (hbk q hq).trans (a.turn.blk_same h hs hso hq not_inBlks_nil), fun q hq ↦ (hsk q hq).trans (a.turn.std_same h hs hso (fun _ hb ↦ absurd hb List.not_mem_nil) hq),
    σ2, R', hal⟩

end Run

end

#guard_axioms to_packet

end ProverAsm.Runtime.X64.PoolInit
