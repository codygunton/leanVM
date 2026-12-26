module

public import ProverAsm.Runtime.X64.PoolInit.TurnClosure

/-!
# A turn's three allocations (x86-64)

`turn_blocks`: from the end of the hooks' part (directive `339`), where the turn holds the new thread's `Thread` at `t`, to
`pthread_attr_init`'s call: the join packet, the boxed closure and the start block allocated and written (`Started`); or an
allocation failed and the machine stops. It joins `to_packet`, `to_closure`, `to_start` (from the closure's block to the
start block's) and `to_attr`.

`Started` holds what the new thread finds: no hook, the `Pool`, its number, the packet; the start block's `Thread`, closure
and vtable; the counts of the `Thread` and the packet `2`.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverX64V3Clmul (walk_df)
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

@[expose] public section

/-- The closure's words at `f`: no hook, the `Pool` `p`, the thread's number `i`, the packet `pk`. Its word at `48` holds one
flag byte and padding, not stated. -/
def ClosureAt (d : DataMem) (f p pk : BitVec 64) (i : Nat) : Prop :=
  WordAt d f 8 0 ∧ WordAt d (f + 8#64) 8 8 ∧ WordAt d (f + 16#64) 8 0 ∧ WordAt d (f + 24#64) 8 0 ∧
    WordAt d (f + 32#64) 8 p.toNat ∧ WordAt d (f + 40#64) 8 i ∧ WordAt d (f + 56#64) 8 pk.toNat

/-- **The start block** at `s`: the `Thread` `t`, the closure `f`, the closure's vtable. -/
def StartAt [Kraken.Labels] (d : DataMem) (s t f : BitVec 64) : Prop :=
  WordAt d s 8 t.toNat ∧ WordAt d (s + 8#64) 8 f.toNat ∧
    WordAt d (s + 16#64) 8 (addrOf threadVtableLabel).toNat

/-- The turn's four blocks, and the others it holds (`N`: the thread's name). -/
def turnBlks (s f pk t : BitVec 64) (N : List Topo.Blk) : List Topo.Blk :=
  (s, 24) :: (f, 64) :: (pk, 48) :: (t, 48) :: N

/-- **What the three allocations leave**, from `d0` to `d`. -/
structure Started [Kraken.Labels] (tb p t : BitVec 64) (i : Nat) (N : List Topo.Blk) (d0 d : DataMem)
    (s f pk : BitVec 64) : Prop where
  start : StartAt d s t f
  clos : ClosureAt d f p pk i
  pack : WordAt d pk 8 2
  strong : WordAt d t 8 2
  rest : ∀ q, InRange (t + 8#64) 40 q → d.get? q = d0.get? q
  name : ∀ q, InBlks N q → d.get? q = d0.get? q
  std : ∀ q, StdStatic tb q → d.get? q = d0.get? q

end

public section

theorem ClosureAt.keep {d d' : DataMem} {f p pk : BitVec 64} {i : Nat} (h : ClosureAt d f p pk i)
    (he : ∀ q, InRange f 64 q → d'.get? q = d.get? q) : ClosureAt d' f p pk i := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h7⟩ := h
  exact ⟨word_blk0 (n := 64) (by decide) (by decide) he h0,
    word_blk (o := 8) (n := 64) (by decide) (by decide) he h1, word_blk (o := 16) (n := 64) (by decide) (by decide) he h2,
    word_blk (o := 24) (n := 64) (by decide) (by decide) he h3, word_blk (o := 32) (n := 64) (by decide) (by decide) he h4,
    word_blk (o := 40) (n := 64) (by decide) (by decide) he h5, word_blk (o := 56) (n := 64) (by decide) (by decide) he h7⟩

/-- The bytes of a `Thread` after its strong count are its block's. -/
theorem rest_in {t q : BitVec 64} (hn : NoWrap t 48) (hq : InRange (t + 8#64) 40 q) : InRange t 48 q :=
  in_sub (o := 8) (n := 40) hn (by decide) hq

section Run

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp t e pk f : BitVec 64} {off T i v : Nat}
  {tbs : Nat → BitVec 64} {m : MachineData} {N R : List Topo.Blk}

/-- **From the closure's block to the start block's**: the closure written at `f`, the `Thread`'s count `2`. -/
theorem to_start (hp : Placed code k) (hdk : DfKept) (hmal : MallocSpec rt Sc) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 422))
    (hr : rspOf st.data = fb m + 8#64) (h15 : reg st.data .r15 = t) (hax : reg st.data .rax = f)
    (hw : FrameWords m st.data (closWords t p pk v i)) (ht : WordAt st.data.dmem t 8 1)
    (hpk : WordAt st.data.dmem pk 8 2)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs ((f, 64) :: (pk, 48) :: (t, 48) :: N) R st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 434) ∧
      rspOf st'.data = fb m + 8#64 ∧ reg st'.data .r13 = f ∧ reg st'.data .r15 = t ∧
      reg st'.data .r14 = reg st.data .r14 ∧ reg st'.data .rbx = reg st.data .rbx ∧
      reg st'.data .rbp = reg st.data .rbp ∧ FrameWords m st'.data [(24, t.toNat), (168, v)] ∧
      ClosureAt st'.data.dmem f p pk i ∧ WordAt st'.data.dmem pk 8 2 ∧ WordAt st'.data.dmem t 8 2 ∧
      (∀ q, InRange (t + 8#64) 40 q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ q, InBlks N q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ q, StdStatic tb q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∃ σ2 R', (reg st'.data .rax = 0 ∧
          TurnAt rt Sc σ c P tb off T m p wp i σ2 tbs ((f, 64) :: (pk, 48) :: (t, 48) :: N) R' st'.data) ∨
        (reg st'.data .rax ≠ 0 ∧ TurnAt rt Sc σ c P tb off T m p wp i σ2 tbs
          (turnBlks (reg st'.data .rax) f pk t N) R' st'.data))) st := by
  have hsym : "malloc" ∈ runtimeSyms := by decide
  have hro := readOnly_got h hs hsym
  have hgot := (h.rtp.2.2.2.2.1.1 _ hsym).1
  have mf : (f, 64) ∈ ((f, 64) :: (pk, 48) :: (t, 48) :: N) := List.mem_cons_self
  have mp : (pk, 48) ∈ ((f, 64) :: (pk, 48) :: (t, 48) :: N) := List.mem_cons_of_mem _ List.mem_cons_self
  have mt : (t, 48) ∈ ((f, 64) :: (pk, 48) :: (t, 48) :: N) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨a1, a2⟩ := List.pairwise_cons.1 hi.apart
  have aft : Apart f 64 t 48 := a1 (t, 48) (List.mem_cons_of_mem _ List.mem_cons_self)
  have afp : Apart f 64 pk 48 := a1 (pk, 48) List.mem_cons_self
  have apt : Apart pk 48 t 48 := (List.pairwise_cons.1 a2).1 (t, 48) List.mem_cons_self
  let env : Env := { Env.ofMachine st.data [(fb m, 744), (f, 64), (t, 48), (gotAddr "malloc", 8)]
    (fun j ↦ if j = 0 then p else if j = 1 then BitVec.ofNat 64 i else pk) (Host.addrOf (k + 434)).toBitVec with
    roRegions := [3] }
  have hU : ∀ b ∈ [(f, 64), (t, 48)], b ∈ ((f, 64) :: (pk, 48) :: (t, 48) :: N) := fun b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact mf
    · exact mt
  have hwf : env.WFRo := hi.wf h (Us := [(f, 64), (t, 48)]) (Rs := [(gotAddr "malloc", 8)]) rfl rfl
    (fun r h1 h2 ↦ ro_one (n := 3) h1 h2) (fun b hb ↦ ⟨hU b hb, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact show 0 < 64 by decide
      · exact show 0 < 48 by decide⟩) (List.pairwise_pair.mpr aft) fun r hr ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact hro
  have hm : Match env startS st.data := by
    have hb : Match env (initRo [3] [744, 64, 48, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.r15, .ptr 2 0)]
        [(gotLabel "malloc", 3)]) st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, hax.trans (ptr0_eval env 1).symm,
        h15.trans (ptr0_eval env 2).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
      exact hr.trans (rsp8 rfl).symm
    refine ((((((((hb.withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes
      ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_
    · exact known_word (x := (Kraken.label! "malloc").toBitVec.toNat) (wz (hi.ro_word hro hgot)) (by decide)
        (ofNat_toNat64 _).symm
    · exact known_word (x := 1) (wz ht) (by decide) rfl
    · exact known_word (x := 0) (hw (56, 0) (by simp [closWords])) (by decide) rfl
    · exact known_word (x := 8) (hw (64, 8) (by simp [closWords])) (by decide) rfl
    · exact known_word (x := 0) (hw (72, 0) (by simp [closWords])) (by decide) rfl
    · exact known_word (x := 0) (hw (80, 0) (by simp [closWords])) (by decide) rfl
    · exact known_word (x := p.toNat) (hw (88, p.toNat) (by simp [closWords])) (by decide) (ofNat_toNat64 p).symm
    · exact known_word (x := i) (hw (96, i) (by simp [closWords])) (by decide) rfl
    · exact known_word (x := pk.toNat) (hw (112, pk.toNat) (by simp [closWords])) (by decide) (ofNat_toNat64 pk).symm
  refine Eventually.bind (walk_df hp hdk wA3 hwf (by
    intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> first | trivial | rfl) hpc hm) fun st1 ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact (stop_at hp h.rtp s636 (j' := 640) (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hh.2.2
      ((hh.1.regs _ _ wA3_rsp).trans (rsp8 rfl)) fun q hq ↦ hh.1.kept_ro hwf q (hi.fr.1 q hq)).mono fun _ h ↦ .inl h
  have hm1 : Match env wA3.S1 st1.data := hh.1
  have hdf1 : st1.data.df = false := hdf.trans hi.df
  have ht1 := hi.walk h hs hwf (Us := [(f, 64), (t, 48)]) (Rs := [(gotAddr "malloc", 8)]) rfl rfl hU hm1 rfl wA3_ok hdf1
  have hso := walk_same h hwf (Us := [(f, 64), (t, 48)]) (Rs := [(gotAddr "malloc", 8)]) rfl rfl hm1 rfl wA3_ok
  have hb0 : env.regions[0]? = some (fb m, 744) := rfl
  have hb1 : env.regions[1]? = some (f, 64) := rfl
  have hb2 : env.regions[2]? = some (t, 48) := rfl
  obtain ⟨hrsp, hrdi, hr13, hr15, hrbx, hrbp, hr14⟩ := wA3_regs
  have hret : retOf st1.data = Host.addrOf (k + 434) := hh.2.2.2
  have hw1 : FrameWords m st1.data [(24, t.toNat), (168, v)] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact word_kept hm1 (o := 24) hb0 (by decide) (wA3_free 24 (by decide)) (hw (24, t.toNat) (by simp [closWords]))
    · exact word_kept hm1 (o := 168) hb0 (by decide) (wA3_free 168 (by decide)) (hw (168, v) (by simp [closWords]))
  have hi64 : i < 256 ^ 8 := wordAt_lt (hw (96, i) (by simp [closWords]))
  have hc1 : ClosureAt st1.data.dmem f p pk i := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := wordAt_leaf hm1 (r := 1) (o := 0) (w := 8) (x := 0) (v := .lit 0) hb1 (by decide) (by decide) (by decide)
        rfl (wA3_clos (0, .lit 0) (by simp))
      rwa [BitVec.add_zero] at this
    · exact wordAt_leaf hm1 (o := 8) (v := .lit 8) hb1 (by decide) (by decide) (by decide) rfl
        (wA3_clos (8, .lit 8) (by simp))
    · exact wordAt_leaf hm1 (o := 16) (v := .lit 0) hb1 (by decide) (by decide) (by decide) rfl
        (wA3_clos (16, .lit 0) (by simp))
    · exact wordAt_leaf hm1 (o := 24) (v := .lit 0) hb1 (by decide) (by decide) (by decide) rfl
        (wA3_clos (24, .lit 0) (by simp))
    · exact wordAt_leaf hm1 (o := 32) (v := .var 0) hb1 (by decide) (by decide) p.isLt (ofNat_toNat64 p).symm
        (wA3_clos (32, .var 0) (by simp))
    · exact wordAt_leaf hm1 (o := 40) (v := .var 1) hb1 (by decide) (by decide) hi64 rfl
        (wA3_clos (40, .var 1) (by simp))
    · exact wordAt_leaf hm1 (o := 56) (v := .var 2) hb1 (by decide) (by decide) pk.isLt (ofNat_toNat64 pk).symm
        (wA3_clos (56, .var 2) (by simp))
  have hs1 : WordAt st1.data.dmem t 8 2 := by
    have := wordAt_leaf hm1 (r := 2) (o := 0) (w := 8) (x := 2) (v := .lit 2) hb2 (by decide) (by decide) (by decide) rfl
      wA3_thread
    rwa [BitVec.add_zero] at this
  have hp1 : ∀ q, InRange pk 48 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hi.blk_same h hs hso ⟨(pk, 48), mp, hq⟩ fun ⟨b, hb, hq'⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact off_of_apart afp (hi.sized mf).2 (hi.sized mp).2 hq hq'
      · exact off_of_apart apt (hi.sized mp).2 (hi.sized mt).2 hq' hq
  have hbN : ∀ b ∈ N, b ∈ (f, 64) :: (pk, 48) :: (t, 48) :: N := fun b hb ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have hn1 : ∀ b ∈ N, ∀ q, InRange b.1 b.2 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun b hb q hq ↦
    hi.blk_same h hs hso ⟨b, hbN b hb, hq⟩ fun ⟨b', hb', hq'⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact off_of_apart (a1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) (hi.sized mf).2
          (hi.sized (hbN b hb)).2 hq hq'
      · exact off_of_apart ((List.pairwise_cons.1 (List.pairwise_cons.1 a2).2).1 b hb) (hi.sized mt).2
          (hi.sized (hbN b hb)).2 hq hq'
  have hr1 : ∀ q, InRange (t + 8#64) 40 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := exists_of_inRange hq
    rw [show t + 8#64 + BitVec.ofNat 64 j = t + BitVec.ofNat 64 (8 + j) from addr_add _ _ _,
      hm1.mem 2 t 48 hb2 (8 + j) (by omega)]
    unfold memByte
    rw [wA3_tail j hj]
    rfl
  refine (turn_malloc hmal h hs (N := 24) (by decide) (by decide) hh.2.2.1 ht1
    ((hm1.regs _ _ hrsp).trans (ptr0_eval env 0)) (hm1.regs _ _ hrdi)).mono
    fun st2 ⟨hpc2, hr2, hsv, hfk, hbk, hsk, σ2, R', hal⟩ ↦ .inr ?_
  have hbf : ∀ q, InRange f 64 q → _ := fun q hq ↦ hbk q ⟨(f, 64), mf, hq⟩
  have hbp : ∀ q, InRange pk 48 q → _ := fun q hq ↦ hbk q ⟨(pk, 48), mp, hq⟩
  have hbt : ∀ q, InRange t 48 q → _ := fun q hq ↦ hbk q ⟨(t, 48), mt, hq⟩
  exact ⟨hpc2.trans hret, hr2, (hsv .r13 rfl).trans ((hm1.regs _ _ hr13).trans (ptr0_eval env 1)),
    (hsv .r15 rfl).trans ((hm1.regs _ _ hr15).trans (ptr0_eval env 2)), (hsv .r14 rfl).trans (hm1.regs _ _ hr14),
    (hsv .rbx rfl).trans (hm1.regs _ _ hrbx), (hsv .rbp rfl).trans (hm1.regs _ _ hrbp), hw1.keep (by simp) hfk,
    hc1.keep hbf, word_blk0 (n := 48) (by decide) (by decide) (fun q hq ↦ (hbp q hq).trans (hp1 q hq)) hpk,
    word_blk0 (n := 48) (by decide) (by decide) hbt hs1,
    fun q hq ↦ (hbt q (rest_in (hi.sized mt).2 hq)).trans (hr1 q hq),
    fun q ⟨b, hb, hq⟩ ↦ (hbk q ⟨b, hbN b hb, hq⟩).trans (hn1 b hb q hq),
    fun q hq ↦ (hsk q hq).trans (hi.std_same h hs hso hU hq), σ2, R', hal⟩

/-- **At `pthread_attr_init`'s call**, the turn holding its four blocks. -/
structure AtAttr (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat) (m : MachineData)
    (p wp : BitVec 64) (i : Nat) (σ1 : RtState) (tbs : Nat → BitVec 64) (t e : BitVec 64) (v : Nat) (d0 : DataMem)
    (N R : List Topo.Blk) (s f pk : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "pthread_attr_init"
  ret : retOf st.data = Host.addrOf (k + 443)
  rsp : rspOf st.data = fb m
  rdi : reg st.data .rdi = fb m + BitVec.ofNat 64 248
  r12 : reg st.data .r12 = s
  r13 : reg st.data .r13 = f
  r14 : reg st.data .r14 = e
  r15 : reg st.data .r15 = t
  rbx : reg st.data .rbx = pk
  rbp : reg st.data .rbp = BitVec.ofNat 64 (i + 1)
  words : FrameWords m st.data [(24, t.toNat), (168, v)]
  made : Started tb p t i N d0 st.data.dmem s f pk
  turn : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs (turnBlks s f pk t N) R st.data

/-- **From the start block to `pthread_attr_init`'s call**: the start block written at `s`. -/
theorem to_attr (hp : Placed code k) (hdk : DfKept) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hro : ReadOnly Sc σ c P tb m (gotAddr "pthread_attr_init", 8))
    (hgot : WordAt m.dmem (gotAddr "pthread_attr_init") 8 (Kraken.label! "pthread_attr_init").toBitVec.toNat)
    {st : MachineState} {s : BitVec 64} {d0 : DataMem} (hpc : st.pc = Host.addrOf (k + 434))
    (hr : rspOf st.data = fb m + 8#64) (h13 : reg st.data .r13 = f) (h15 : reg st.data .r15 = t)
    (h14 : reg st.data .r14 = e) (hbx : reg st.data .rbx = pk) (hbp : reg st.data .rbp = BitVec.ofNat 64 (i + 1))
    (hax : reg st.data .rax = s) (hw : FrameWords m st.data [(24, t.toNat), (168, v)])
    (hc : ClosureAt st.data.dmem f p pk i) (hpk : WordAt st.data.dmem pk 8 2) (ht : WordAt st.data.dmem t 8 2)
    (hrest : ∀ q, InRange (t + 8#64) 40 q → st.data.dmem.get? q = d0.get? q)
    (hname : ∀ q, InBlks N q → st.data.dmem.get? q = d0.get? q)
    (hstd : ∀ q, StdStatic tb q → st.data.dmem.get? q = d0.get? q)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs (turnBlks s f pk t N) R st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      AtAttr k rt Sc σ c P tb off T m p wp i σ1 tbs t e v d0 N R s f pk st') st := by
  have ms : (s, 24) ∈ turnBlks s f pk t N := List.mem_cons_self
  have mf : (f, 64) ∈ turnBlks s f pk t N := List.mem_cons_of_mem _ List.mem_cons_self
  have mp : (pk, 48) ∈ turnBlks s f pk t N := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have mt : (t, 48) ∈ turnBlks s f pk t N :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have as := (List.pairwise_cons.1 hi.apart).1
  let env : Env := { Env.ofMachine st.data [(fb m, 744), (s, 24), (gotAddr "pthread_attr_init", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 443)).toBitVec with roRegions := [2] }
  have hU : ∀ b ∈ [(s, 24)], b ∈ turnBlks s f pk t N := fun b hb ↦ by
    rw [List.mem_singleton] at hb; subst hb; exact ms
  have hwf : env.WFRo := hi.wf h (Us := [(s, 24)]) (Rs := [(gotAddr "pthread_attr_init", 8)]) rfl rfl
    (fun r h1 h2 ↦ ro_one (n := 2) h1 h2) (fun b hb ↦ ⟨hU b hb, by
      rw [List.mem_singleton] at hb; subst hb; exact show 0 < 24 by decide⟩) (List.pairwise_singleton _ _) fun r hr ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact hro
  have hm : Match env attrS st.data := by
    have hb : Match env (initRo [2] [744, 24, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)] [(gotLabel "pthread_attr_init", 2)])
        st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, hax.trans (ptr0_eval env 1).symm, trivial⟩ ⟨rfl, trivial⟩
        trivial trivial
      exact hr.trans (rsp8 rfl).symm
    exact hb.withKnownBytes (known_word (x := (Kraken.label! "pthread_attr_init").toBitVec.toNat)
      (wz (hi.ro_word hro hgot)) (by decide) (ofNat_toNat64 _).symm)
  refine Eventually.bind (walk_df hp hdk wA4 hwf (by
    intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> first | trivial | rfl) hpc hm) fun st1 ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact (stop_at hp h.rtp s641 (j' := 645) (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hh.2.2
      ((hh.1.regs _ _ wA4_rsp).trans (rsp8 rfl)) fun q hq ↦ hh.1.kept_ro hwf q (hi.fr.1 q hq)).mono fun _ h ↦ .inl h
  have hm1 : Match env wA4.S1 st1.data := hh.1
  have hso := walk_same h hwf (Us := [(s, 24)]) (Rs := [(gotAddr "pthread_attr_init", 8)]) rfl rfl hm1 rfl wA4_ok
  have hb0 : env.regions[0]? = some (fb m, 744) := rfl
  have hb1 : env.regions[1]? = some (s, 24) := rfl
  obtain ⟨hrsp, hrdi, hr12⟩ := wA4_regs
  obtain ⟨hr13, hr15, hrbx, hrbp, hr14⟩ := wA4_more
  -- the other blocks are as they were
  have hoth : ∀ {b : Topo.Blk}, b ∈ (f, 64) :: (pk, 48) :: (t, 48) :: N → ∀ q, InRange b.1 b.2 q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun {b} hb q hq ↦
    hi.blk_same h hs hso ⟨b, List.mem_cons_of_mem _ hb, hq⟩ fun hq' ↦
      off_of_apart (as b hb) (hi.sized ms).2 (hi.sized (List.mem_cons_of_mem _ hb)).2 hq (inBlks_single.mp hq')
  have hof := hoth (b := (f, 64)) List.mem_cons_self
  have hop := hoth (b := (pk, 48)) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hot := hoth (b := (t, 48)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine .done _ (.inr ⟨hh.2.2.1, hh.2.2.2, (hm1.regs _ _ hrsp).trans (ptr0_eval env 0), hm1.regs _ _ hrdi,
    (hm1.regs _ _ hr12).trans (ptr0_eval env 1), (hm1.regs _ _ hr13).trans h13, (hm1.regs _ _ hr14).trans h14,
    (hm1.regs _ _ hr15).trans h15, (hm1.regs _ _ hrbx).trans hbx, (hm1.regs _ _ hrbp).trans hbp, fun x hx ↦ ?_,
    ⟨⟨?_, ?_, ?_⟩, hc.keep hof, word_blk0 (n := 48) (by decide) (by decide) hop hpk,
      word_blk0 (n := 48) (by decide) (by decide) hot ht,
      fun q hq ↦ (hot q (rest_in (hi.sized mt).2 hq)).trans (hrest q hq),
      fun q ⟨b, hb, hq⟩ ↦ (hoth (b := b) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
        q hq).trans (hname q ⟨b, hb, hq⟩),
      fun q hq ↦ (hi.std_same h hs hso hU hq).trans (hstd q hq)⟩,
    hi.walk h hs hwf (Us := [(s, 24)]) (Rs := [(gotAddr "pthread_attr_init", 8)]) rfl rfl hU hm1 rfl wA4_ok
      (hdf.trans hi.df)⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact word_kept hm1 (o := 24) hb0 (by decide) (wA4_free 24 (by decide)) (hw (24, t.toNat) (by simp))
    · exact word_kept hm1 (o := 168) hb0 (by decide) (wA4_free 168 (by decide)) (hw (168, v) (by simp))
  · have := wordAt_leaf hm1 (r := 1) (o := 0) (w := 8) (x := t.toNat) (v := .reg .r15) hb1 (by decide) (by decide) t.isLt
      (h15.trans (ofNat_toNat64 t).symm) (wA4_words (0, .reg .r15) (by simp))
    rwa [BitVec.add_zero] at this
  · exact wordAt_leaf hm1 (o := 8) (v := .reg .r13) hb1 (by decide) (by decide) f.isLt
      (h13.trans (ofNat_toNat64 f).symm) (wA4_words (8, .reg .r13) (by simp))
  · exact wordAt_leaf hm1 (o := 16) (v := .label threadVtableLabel) hb1 (by decide) (by decide) (BitVec.isLt _)
      (ofNat_toNat64 _).symm (wA4_words (16, .label threadVtableLabel) (by simp))

/-- **A turn's three allocations**, from the end of the hooks' part to `pthread_attr_init`'s call, or a stop. The GOT slot of
`pthread_attr_init` is a fact of the loaded image. -/
theorem turn_blocks (hp : Placed code k) (hdk : DfKept) (hmal : MallocSpec rt Sc) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) (hro : ReadOnly Sc σ c P tb m (gotAddr "pthread_attr_init", 8))
    (hgot : WordAt m.dmem (gotAddr "pthread_attr_init") 8 (Kraken.label! "pthread_attr_init").toBitVec.toNat)
    {st : MachineState} (a : AtPacket k rt Sc σ c P tb off T m p wp i σ1 tbs t e v N R st)
    (ht : WordAt st.data.dmem t 8 1) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ σ2 R' s f pk,
      AtAttr k rt Sc σ c P tb off T m p wp i σ2 tbs t e v st.data.dmem N R' s f pk st') st := by
  have htn : NoWrap t 48 := (a.turn.sized List.mem_cons_self).2
  refine Eventually.bind (to_packet hp hdk hmal h hs a) fun st1 ⟨hpc1, hr1, h131, h141, h151, hbp1, hw1, hk1, hs1, σ2, R1,
    hal1⟩ ↦ ?_
  rcases hal1 with ⟨hz, hi1⟩ | ⟨-, hi1⟩
  · exact (alloc_stop hp h.rtp wF1 wF_rsp.1 s631 (j' := 635) (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc1 hr1 hz
      hi1.fr.1).mono fun _ h ↦ .inl h
  have ht1 : WordAt st1.data.dmem t 8 1 := word_blk0 (n := 48) (by decide) (by decide) (fun q hq ↦ hk1 q ⟨_, List.mem_cons_self, hq⟩) ht
  refine Eventually.bind (to_closure hp hdk hmal h hs hpc1 hr1 h131 h141 h151 hbp1 rfl hw1 hi1) fun st2 hst2 ↦ ?_
  rcases hst2 with hst | ⟨hpc2, hr2, h142, h152, hbx2, hbp2, hw2, hpk2, hk2, hs2, σ3, R2, hal2⟩
  · exact .done _ (.inl hst)
  rcases hal2 with ⟨hz, hi2⟩ | ⟨-, hi2⟩
  · exact (alloc_stop hp h.rtp wF2 wF_rsp.2.1 s636 (j' := 640) (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc2 hr2 hz
      hi2.fr.1).mono fun _ h ↦ .inl h
  have ht2 : WordAt st2.data.dmem t 8 1 := word_blk0 (n := 48) (by decide) (by decide) (fun q hq ↦ hk2 q ⟨_, List.mem_cons_self, hq⟩) ht1
  refine Eventually.bind (to_start hp hdk hmal h hs hpc2 hr2 h152 rfl hw2 ht2 hpk2 hi2) fun st3 hst3 ↦ ?_
  rcases hst3 with hst | ⟨hpc3, hr3, h133, h153, h143, hbx3, hbp3, hw3, hc3, hpk3, ht3, hk3, hn3, hs3, σ4, R3, hal3⟩
  · exact .done _ (.inl hst)
  rcases hal3 with ⟨hz, hi3⟩ | ⟨-, hi3⟩
  · exact (alloc_stop hp h.rtp wF3 wF_rsp.2.2 s641 (j' := 645) (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc3 hr3 hz
      hi3.fr.1).mono fun _ h ↦ .inl h
  refine (to_attr hp hdk h hs hro hgot (d0 := st.data.dmem) hpc3 hr3 h133 h153 (h143.trans h142) (hbx3.trans hbx2)
    (hbp3.trans hbp2) rfl hw3 hc3 hpk3 ht3
    (fun q hq ↦ (hk3 q hq).trans ((hk2 q ⟨_, List.mem_cons_self, rest_in htn hq⟩).trans
      (hk1 q ⟨_, List.mem_cons_self, rest_in htn hq⟩)))
    (fun q ⟨b, hb, hq⟩ ↦ (hn3 q ⟨b, hb, hq⟩).trans ((hk2 q ⟨b, List.mem_cons_of_mem _ hb, hq⟩).trans
      (hk1 q ⟨b, List.mem_cons_of_mem _ hb, hq⟩)))
    (fun q hq ↦ (hs3 q hq).trans ((hs2 q hq).trans (hs1 q hq))) hi3).mono fun st' h' ↦ h'.imp_right fun h' ↦
      ⟨σ4, R3, _, _, _, h'⟩

end Run

end

#guard_axioms turn_blocks

end ProverAsm.Runtime.X64.PoolInit
