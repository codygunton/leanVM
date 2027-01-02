module

public import ProverAsm.Witness.X64.Tramp.Fc.Free
public import ProverAsm.Witness.X64.Tramp.Fc.Copy0
public import ProverAsm.Witness.X64.Tramp.Fc.Env
public import ProverAsm.Witness.X64.Tramp.Fc.SliceSpec
public import ProverAsm.Witness.X64.Tramp.Fc.LinearPiece
public import ProverAsm.Witness.X64.Tramp.Fc.ChiSpec
public import ProverAsm.Witness.X64.FcLanes.Spec

/-!
# `from_committed`'s trampoline's claims

`fc_claim`: the trampoline's claims run confined and leave no block (`FcEnv.Claims`): the extent's blocks of the claim's tasks hold the
model's values.

A claim's walk (`fc_go`): the prologue to the task loop's head, the tasks (`tasks_go`, by recursion on the tasks left), the return
(`FcPost`). A task (`task_go`), its six calls of the allocator the ends of its segments: the inputs' allocation; the gather and the state's
allocation; `u`'s allocation; the slice, round `0`'s copy, the round loop (`block_step`) and `u`'s free; the state's free; the inputs' free.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (FcLanesSpec Table tableAddr TablesIn InTables)
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx} {tb : BitVec 64} {stop : MachineState → Prop}

/-- **A task between its allocations and its frees**: the slice, the first round's copy, the rounds. -/
theorem block_step (hp : Placed code k) (hx : Ok x) (hlanes : FcLanesSpec x.rt x.S') (hslice : FcSliceSpec x.rt k)
    (hlin : FcLinearSpec x.rt k) (hchi : FcChiSpec x.rt k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c150 (P150 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g)) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out (Hb x) c27 (P27 x) g' st' (rtRel x.Oth) ∧ SameT g g') st := by
  refine (c150_step hx hslice hA).bindR fun s1 h1 ↦ ?_
  refine (c653_step hp hx h1).bindR fun s2 ⟨g2, h2, e2⟩ ↦ ?_
  have r3 := c654_step hp hx h2
  rw [e2.2] at r3
  refine r3.bindR fun s3 ⟨g3, h3, e3⟩ ↦ ?_
  have r4 := c694_step hp hx hlanes h3
  rw [e3.2, e2.2] at r4
  refine r4.bindR fun s4 ⟨g4, h4, e4⟩ ↦ ?_
  have r5 := c696_step hp hx h4
  rw [e4.2, e3.2, e2.2] at r5
  refine r5.bindR fun s5 ⟨g5, h5, e5⟩ ↦ ?_
  have r6 := round_loop hp hx hlin hchi hlanes 24 g5 s5 h5 (Nat.sub_le _ _)
  have e := ((e2.trans e3).trans e4).trans e5
  rw [e.2] at r6
  exact r6.monoR fun s6 ⟨g6, h6, e6⟩ ↦ ⟨g6, h6, e.trans e6⟩

/-- What the claim's walk ends with: no block held, the return with `FcPost`. -/
def GoEnd (x : Ctx) (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  bs = [] ∧ st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧ FcPost x st.data

/-- **The rest of the claim's walk** from `st`, the claim holding `bs`, with `n` more calls of the allocator. -/
abbrev Go (x : Ctx) (tb : BitVec 64) (stop : MachineState → Prop) (n : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  AllocGo x.rt x.S tb x.R x.W x.m0 (fun _ _ ↦ True) stop (GoEnd x) n bs st

/-- A run to a call of the allocator, and the walk from each state that its return allows. -/
theorem Go.call {n : Nat} {bs : List (BitVec 64 × Nat)} {st : MachineState} {G : List (BitVec 64 × Nat) → MachineState → Prop}
    (h : Eventually (x.tr bs) (fun st' ↦ stop st' ∨ AllocCall x.rt x.S tb x.R x.W x.m0 bs st' G) st)
    (hG : ∀ bs' st', G bs' st' → Go x tb stop n bs' st') : Go x tb stop (n + 1) bs st := by
  rw [Go, AllocGo]
  exact (ran h).monoR fun st1 ⟨h1, hr⟩ ↦ h1.imp_right fun hc ↦ ⟨hr, hc.mono fun bs' st' h2 ↦ ⟨trivial, hG bs' st' h2⟩⟩

/-- A run with no call, and the walk from its end. -/
theorem Go.run {n : Nat} {bs : List (BitVec 64 × Nat)} {st : MachineState}
    (h : Eventually (x.tr bs) (fun st' ↦ stop st' ∨ Go x tb stop n bs st') st) : Go x tb stop n bs st :=
  AllocGo.run ((ran h).monoR fun _ ⟨h1, hr⟩ ↦ h1.imp_right fun h2 ↦ ⟨hr, h2⟩)

/-- **A task's calls** after the inputs' allocation: five more. -/
theorem task_go (hstop : ∀ st, ClaimNull (fcCalls k) st → stop st) (hp : Placed code k) (hx : Ok x) (hlanes : FcLanesSpec x.rt x.S')
    (hslice : FcSliceSpec x.rt k) (hlin : FcLinearSpec x.rt k) (hchi : FcChiSpec x.rt k) {n : Nat} {bs : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c49 (P49 x bs) g st (rtRel x.Oth))
    (cont : ∀ g' st', At2 k x.m0 48 x.Out (Hb x) c39 (PF x fun _ ↦ []) g' st' (rtRel x.Oth) → g' 25 = g 25 → Go x tb stop n [] st') :
    Go x tb stop (n + 5) bs st := by
  have stp : ∀ {s : MachineState} {m : Nat} {bs : List (BitVec 64 × Nat)}, ClaimNull (fcCalls k) s →
      Eventually (x.tr bs) (fun st' ↦ stop st' ∨ Go x tb stop m bs st') s := fun h ↦ .done _ (.inl (hstop _ h))
  refine Go.run ((c49_step hp hx hA).bindR fun s1 h ↦ h.elim (fun ⟨g1, h1, e1, hbs⟩ ↦ ?_) stp)
  subst hbs
  refine (c52_step hp hx h1).monoR fun s2 h2 ↦ .inr ?_
  refine Go.call ((c120_step (tb := tb) hp hx h2).monoR fun _ h ↦ .inr h) fun bs3 s3 ⟨g3, h3, e3⟩ ↦ ?_
  refine Go.call ((c141_step (tb := tb) hp hx h3).monoR fun _ h ↦ h.symm.imp_left (hstop _)) fun bs4 s4 ⟨g4, h4, e4⟩ ↦ ?_
  refine Go.run ((c147_step hp hx h4).bindR fun s5 h ↦ h.elim (fun ⟨g5, h5, e5, hbs⟩ ↦ ?_) stp)
  subst hbs
  refine (block_step hp hx hlanes hslice hlin hchi h5).monoR fun s6 ⟨g6, h6, e6⟩ ↦ .inr ?_
  rw [← e6.2]
  refine Go.call ((c27_step (tb := tb) hp hx h6).monoR fun _ h ↦ .inr h) fun bs7 s7 ⟨g7, h7, e7, hbs⟩ ↦ ?_
  subst hbs
  refine Go.call ((c35_step (tb := tb) hp hx h7).monoR fun _ h ↦ .inr h) fun bs8 s8 ⟨g8, h8, e8, hbs⟩ ↦ ?_
  subst hbs
  refine Go.call ((c37_step (tb := tb) hp hx h8).monoR fun _ h ↦ .inr h) fun bs9 s9 ⟨g9, h9, e9, hbs⟩ ↦ ?_
  subst hbs
  exact cont g9 s9 h9 (by rw [e9, e8, e7, e6.1, e5, e4, e3, e1])

/-- **The claim's tasks**, from the loop's head to the return: six calls for each. -/
theorem tasks_go (hstop : ∀ st, ClaimNull (fcCalls k) st → stop st) (hp : Placed code k) (hx : Ok x) (hlanes : FcLanesSpec x.rt x.S')
    (hslice : FcSliceSpec x.rt k) (hlin : FcLinearSpec x.rt k) (hchi : FcChiSpec x.rt k) : ∀ n (g : Nat → BitVec 64) (st : MachineState),
      At2 k x.m0 48 x.Out (Hh x) head (Ph x) g st (rtRel x.Oth) → x.stop - (g 25).toNat = n + 1 →
      Go x tb stop (6 * (n + 1)) [] st
  | n, g, st, hA, hn => by
    refine head_go (n := 6 * n + 5) hp hx hA fun g1 s1 bs1 h1 e1 ↦ ⟨trivial, ?_⟩
    refine task_go hstop hp hx hlanes hslice hlin hchi h1 fun g2 s2 h2 e2 ↦ Go.run ((c39_step hp hx h2).bindR fun s3 h3 ↦ ?_)
    rw [e2, e1] at h3
    rcases h3 with ⟨g3, h3, e3⟩ | ⟨g3, h3, e3⟩
    · cases n with
      | zero => have := h3.p.2.1.2.1; omega
      | succ n => exact .done _ (.inr (tasks_go hstop hp hx hlanes hslice hlin hchi n g3 s3 h3 (by omega)))
    · obtain rfl : n = 0 := by omega
      refine .done _ (.inr ?_)
      show AllocGo _ _ _ _ _ _ _ _ _ 0 [] s3
      rw [AllocGo]
      exact (ran (c880_exit hp hx h3)).monoR fun _ ⟨h, r⟩ ↦ .inr ⟨r, rfl, h⟩

/-- **`from_committed`'s trampoline on a claim**, from its entry: the return with `FcPost`, no block held, or a stop after one of its
`calloc`s failed. -/
theorem fc_go (hstop : ∀ st, ClaimNull (fcCalls k) st → stop st) (hp : Placed code k) (hx : Ok x) (hlanes : FcLanesSpec x.rt x.S')
    (hslice : FcSliceSpec x.rt k) (hlin : FcLinearSpec x.rt k) (hchi : FcChiSpec x.rt k) :
    Go x tb stop (6 * (x.stop - x.start)) [] ⟨x.m0, Host.addrOf k⟩ :=
  Go.run ((to_c10 hp hx).bindR fun _ ⟨_, h1, _⟩ ↦ (c10_step hp hx h1).monoR fun st2 ⟨g2, h2, e2, _⟩ ↦ .inr (by
    have hs := hx.claim
    obtain ⟨n, hn⟩ : ∃ n, x.stop - x.start = n + 1 := ⟨x.stop - x.start - 1, by omega⟩
    rw [hn]
    exact tasks_go hstop hp hx hlanes hslice hlin hchi n g2 st2 h2 (by rw [e2]; exact hn)))

end

/-! ## The job -/

/-- **A claim of the job**, as the cut proof's `Ctx`: `R` what it reads outside its stack, `W` what it writes. -/
def FcEnv.ctx (e : FcEnv) (m : MachineData) (rt : Runtime) (S S' : Nat) (R W : BitVec 64 → Prop) (cl : Claim) : Ctx where
  m0 := m
  rt := rt
  S := S
  S' := S'
  R := R
  W := W
  start := cl.start
  stop := cl.stop
  data := e.data
  c := e.c
  np := e.np
  dp := e.dp
  sl := e.sl
  cm := e.cm
  len := e.len
  n := e.n
  depth := e.depth
  ext := e.ext
  written := e.written
  cap := e.cap
  arr := e.arr

section
variable [Host] {k : Nat} {e : FcEnv} {S S' : Nat}

/-- **A claim's `Ok`**, from the job's facts and the claim's precondition. -/
theorem FcEnv.ok (he : e.Ok S S') {rt : Runtime} (hbud : rt.budget ≤ S') (hgot : ∀ p, e.J p → GotApart p 1) {T : Nat}
    {vt cell tb : BitVec 64} {ids : Prop} {cl : Claim} (hcl : ClaimOf T e.written cl) {m : MachineData}
    (hpre : ClaimPre S (forEachJob fromCommittedTrampoline e.data vt e.written) cell e.Inv e.J
      (fun _ _ ↦ True) cl m) (hgs : GotSeen m S) :
    _root_.ProverAsm.Witness.X64.Tramp.Fc.Ok (e.ctx m rt S S' (RdNum ids tb e.Rd) (blocksW (bufsRanges e.bufs) cl) cl) := by
  obtain ⟨hrdi, hrsi, hrdx, hst, hal, hJ, -, ⟨hsi, htab⟩, -, hdf⟩ := hpre
  have hextJ : ∀ p, InRange e.ext e.extSize p → e.J p := fun p h ↦ .inl ⟨_, List.mem_singleton_self _, h⟩
  have hoff : ∀ p, e.Rd p → ¬ scratchRet m S p ∧ RdNum ids tb e.Rd p := fun p h ↦ ⟨fun hs ↦ hJ p hs (.inr h), .inl h⟩
  have hw : ∀ q ∈ e.ws, ∀ i < 8, e.Rd (q.1 + BitVec.ofNat 64 i) := fun q hq i hi ↦ .inl ⟨q, hq, Run.inRange_add hi⟩
  have hcol : (e.cm, 200 * e.n) ∈ e.rs := by simp [FcEnv.rs]
  have htabR : ∀ p, InTables fcRdTables p → e.Rd p := fun p ⟨t, ht, h⟩ ↦
    .inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), h⟩
  exact
    { rdi := hrdi, rsi := hrsi, rdx := hrdx, claim := hcl.1, inside := hcl.2.1, stack := hst,
      align := hal, big := he.big, budget := hbud, words := hsi.words, noWrap := he.noWrap,
      wordsOff := fun q hq i hi ↦ (hoff _ (hw q hq i hi)).1, closure := he.closure,
      slNoWrap := he.slNoWrap, got := hgs,
      wordsR := fun q hq i hi ↦ ⟨(hoff _ (hw q hq i hi)).2, hgot _ (.inr (hw q hq i hi))⟩, df := hdf, extNoWrap := he.extNoWrap,
      extMapped := hsi.bufs _ (List.mem_singleton_self _),
      extOff := fun p h hs ↦ hJ p hs (hextJ p h), extGot := fun p h ↦ hgot p (hextJ p h),
      extW := fun p ⟨t, h1, h2, h3⟩ ↦ ⟨t, List.mem_range'_1.mpr ⟨h1, by
        have h2' : t < cl.stop := h2
        have := hcl.1; omega⟩, inRanges_bufs.mpr ⟨_, List.mem_singleton_self _, h3⟩⟩,
      wordsExt := fun q hq i hi h ↦ hsi.apart q hq _ (List.mem_singleton_self _) i hi h,
      lenLe := he.lenLe, blocks := he.blocks, colNoWrap := he.colNoWrap,
      colMapped := hsi.reads _ hcol,
      colOff := fun p h ↦ hoff p (.inr ⟨_, hcol, h⟩),
      colExt := he.colExt, slotNoWrap := he.slotNoWrap, tables := htab,
      tabOff := fun p h ↦ ⟨(hoff p (htabR p h)).1, (hoff p (htabR p h)).2, he.tabExt p h⟩,
      linStack := he.linStack, lanesStack := he.lanesStack }

omit [Host] in
/-- **Block `t` of the extent, word by word**: if each of block `t`'s words of every round holds
`f`, every byte of block `t`'s ranges of the extent is `wordByte` of `f`. -/
theorem extBlock_bytes {d : DataMem} {ext : BitVec 64} {w t : Nat} {f : Nat → UInt64}
    (hw : ext.toNat + 8 * (25 * (12800 * w)) ≤ 2 ^ 64) (ht : t < w)
    (h : ∀ r < 25, ∀ k < 12800, WordAt d (ext + BitVec.ofNat 64 (8 * ((r * w + t) * 12800 + k))) 8
      (f ((r * w + t) * 12800 + k)).toNat)
    {p : BitVec 64} (hp : InRanges ((extBuf ext w).ranges t) p) :
    d.get? p = some (wordByte ext f p) := by
  simp only [Buf.ranges, extBuf, ht, ↓reduceIte] at hp
  obtain ⟨a, ha, k, hk, he⟩ := (inRanges_stride rfl ht hw).1 hp
  have e2 : a * (12800 * w) + 12800 * t = (a * w + t) * 12800 := by
    rw [Nat.mul_comm 12800 w, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm t]
  rw [e2] at he
  have hle := slot_le ht ha
  have hx : p = ext + BitVec.ofNat 64 (8 * ((a * w + t) * 12800 + k / 8)) +
      BitVec.ofNat 64 (k % 8) := by
    have h1 := BitVec.toNat_sub p ext
    rw [he] at h1
    have hpl := p.isLt
    have hcl := ext.isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [hx, WordAt.byte (h a ha (k / 8) (by omega)) (by omega)]
  unfold wordByte
  congr 1
  have hoff : (ext + BitVec.ofNat 64 (8 * ((a * w + t) * 12800 + k / 8)) +
      BitVec.ofNat 64 (k % 8) - ext).toNat = 8 * ((a * w + t) * 12800 + k / 8) + k % 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact toNat_add_ofNat_sub _ (by omega)
  rw [hoff, show (8 * ((a * w + t) * 12800 + k / 8) + k % 8) / 8 =
    (a * w + t) * 12800 + k / 8 by omega,
    show (8 * ((a * w + t) * 12800 + k / 8) + k % 8) % 8 = k % 8 by omega, ProverAsm.Runtime.byteOf,
    UInt64.toNat_toBitVec]

/-- **`from_committed`'s claims run confined and leave no block**: the extent's blocks of the claim's tasks hold the model's values. They
stop only where one of their `calloc`s failed. The closure `lanes` is placed at `kL`, `positions::linear` at `kLin`. -/
theorem fc_claim (hp : Placed code k) {kL kLin : Nat} (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure12.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (he : e.Ok S S') {rt : Runtime} (hbud : rt.budget ≤ S')
    (hgot : ∀ p, e.J p → GotApart p 1) {T : Nat} {tbs : Nat → BitVec 64} {vt cell : BitVec 64}
    {stop : MachineState → Prop} (hstop : ∀ st, ClaimNull (fcCalls k) st → stop st) : e.Claims rt S T tbs vt cell stop := by
  intro cl hcl m hpre hgs _ _
  have hx := FcEnv.ok (tb := tbs cl.worker) (ids := False) he hbud hgot hcl hpre hgs
  have hentry : (forEachJob fromCommittedTrampoline e.data vt e.written).entry = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hentry]
  refine AllocGo.mono (fun _ _ h ↦ h) (fun bs st h ↦ ?_) _ _ _ (fc_go (tb := tbs cl.worker) hstop hp hx
    (ProverAsm.Witness.X64.FcLanes.fcLanes_spec hpL he.lanesStack) (fcSlice_spec hp) (fcLinear_spec_placed hp hpLin) (fcChi_spec hp))
  obtain ⟨hbs, hpc, hsp, hsv, hdf, hext⟩ := h
  refine ⟨hbs, hpc, hsp, hsv, hdf, fun p hw ↦ ?_⟩
  have hok : RangesOk (bufsRanges e.bufs) := fun g r hr ↦ by
    obtain ⟨b, hb, hr⟩ := List.mem_flatMap.1 hr
    simp only [FcEnv.bufs, List.mem_singleton] at hb
    subst hb
    unfold Buf.ranges at hr
    split at hr
    · exact strideRanges_ok _ _ _ _ _ (by decide : 8 * 12800 ≤ 2 ^ 64) r hr
    · simp at hr
  rw [FcEnv.eff, get?_blocksEff hok, ite_eq_left hw]
  obtain ⟨t, htm, hin⟩ := hw
  rw [List.mem_range'_1] at htm
  obtain ⟨b, hb, hin⟩ := inRanges_bufs.mp hin
  simp only [FcEnv.bufs, List.mem_singleton] at hb
  subst hb
  have h1 := hcl.1
  have h2 : cl.stop ≤ e.written := hcl.2.1
  rw [extBlock_bytes (f := fcVal (e.ctx m rt S S' (RdNum False (tbs cl.worker) e.Rd) (blocksW (bufsRanges e.bufs) cl) cl)) he.extNoWrap
    (by omega : t < e.written) (fun r hr k hk ↦ hext t htm.1 (show t < cl.stop by omega) r hr k hk) hin]
  rfl

#guard_axioms fc_claim

end

end

end ProverAsm.Witness.X64.Tramp.Fc
