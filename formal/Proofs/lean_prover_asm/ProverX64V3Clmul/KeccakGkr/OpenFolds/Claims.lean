module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Blocks
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Dispatch
import ProverAsm.Heavy

/-!
# `step_sums`' folds: the dispatch, for both copies of the claim's code

- `JobIn`: what the dispatch's start gives of the job's memory and where it lies. `claims_of`: each claim is `ClaimRunSlots` with no slot: it reads
  the job's bytes, writes its groups' places in the output, and keeps two blocks for each of its groups (`FoldsAt`). `folds_use`: the claims
  share nothing.
- `dispatch_of`: from the opening of the dispatch to the end of the site's wait: each group's place in the output holds the `BitFold` of the
  group's row, and its two blocks are live blocks that the claims kept. Its premises on the site are the pool's (`DrainSpecMachine`, `DispatchAt`)
  and the places of the job's bytes; `walk` is the claim's walk in its copy of the code.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.BitFold (newStack inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Prove (FoldAt)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (add_off)

@[expose] public section

/-- The bytes that a claim writes: its groups' places in the output. -/
def outW {K : Nat} (y : Lay K) (c : Claim) (q : BitVec 64) : Prop := ∃ t, c.start ≤ t ∧ t < c.stop ∧ InRange (y.outA t) 56 q

/-- What a claim leaves: its groups' `BitFold`s, with the blocks that it keeps. -/
def foldsQ {K : Nat} (y : Lay K) (c : Claim) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop := FoldsAt y c.start (c.stop - c.start) bs d

/-- **The job's memory at the dispatch's start** `e`, and where it lies: `J` the job's bytes, `R` those that a claim reads. -/
structure JobIn {K : Nat} [Host] (k : Nat) (y : Lay K) (rt : Runtime) (S S' : Nat) (R : BitVec 64 → Prop) (job : Job) (J : BitVec 64 → Prop)
    (e : DataMem) : Prop where
  data : job.data = y.e
  entry : job.entry = Host.addrOf (k + 0)
  tasks : job.tasks = y.gs.length
  room : 216 + newStack S' ≤ S
  budget : rt.budget ≤ S'
  lay : y.In R e
  outNw : NoWrap y.buf (56 * y.gs.length)
  read : ∀ q, R q → J q ∧ ∀ t < y.gs.length, ¬ InRange (y.outA t) 56 q
  out : ∀ t < y.gs.length, ∀ q, InRange (y.outA t) 56 q → J q ∧ ¬ HeapGot q

end

public section

/-- Each task of a tiling is in one of its claims. -/
theorem tiles_cover {T n t : Nat} : ∀ {c : Nat} {cs : List Claim}, Tiles T c n cs → c ≤ t → t < n → ∃ k ∈ cs, k.start ≤ t ∧ t < k.stop
  | c, [], h, h1, h2 => by have : n ≤ c := h; omega
  | c, k :: ks, ⟨e, _, _, _, h⟩, h1, h2 => by
    by_cases ht : t < k.stop
    · exact ⟨k, List.mem_cons_self, by omega, ht⟩
    · obtain ⟨k', hk, h3⟩ := tiles_cover h (by omega) h2
      exact ⟨k', List.mem_cons_of_mem _ hk, h3⟩

/-- The job's memory in a memory that agrees on what a claim reads. -/
theorem Lay.In.agree {K : Nat} {y : Lay K} {R R' : BitVec 64 → Prop} {d d' : DataMem} (h : y.In R d) (hR : ∀ q, R q → R' q) (hd : ∀ q, R q → d'.get? q = d.get? q) : y.In R' d' where
  words p hp := (h.words p hp).of_agree fun i hi ↦ by
    have : ∃ r ∈ y.objs, p.1 = r.1 ∧ p.2.1 + 8 ≤ r.2 := by
      simp only [Lay.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(y.e, 8), by simp [Lay.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(y.clo, 16), by simp [Lay.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(y.clo, 16), by simp [Lay.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(y.bp, 8), by simp [Lay.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(y.f, 16), by simp [Lay.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(y.f, 16), by simp [Lay.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(y.gv, 24), by simp [Lay.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(y.gv, 24), by simp [Lay.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
    obtain ⟨r, hr, e1, e2⟩ := this
    rw [add_off, e1]
    exact hd _ ((h.obj r hr).2 _ (by omega))
  obj r hr := ⟨(h.obj r hr).1, fun i hi ↦ hR _ ((h.obj r hr).2 i hi)⟩
  map r hr i hi := by rw [hd _ ((h.obj r hr).2 i hi)]; exact h.map r hr i hi
  ent t ht := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.ent t ht
    have w : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt d (y.ent t + BitVec.ofNat 64 o) 8 v → WordAt d' (y.ent t + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
      hw.of_agree fun i hi ↦ by rw [add_off]; exact hd _ (h5 _ (by omega))
    exact ⟨w (by decide) h1, w (by decide) h2, w (by decide) h3, h4, fun i hi ↦ hR _ (h5 i hi)⟩
  entMap t ht i hi := by rw [hd _ ((h.ent t ht).2.2.2.2 i hi)]; exact h.entMap t ht i hi
  count := h.count
  win := h.win
  slices := ⟨h.slices.1, fun k hk ↦ by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h.slices.2 k hk
    exact ⟨⟨h1.of_agree fun i hi ↦ by rw [add_off]; exact hd _ (h3 _ (by omega)), h2.of_agree fun i hi ↦ by rw [add_off]; exact hd _ (h3 _ (by omega))⟩,
      fun i hi ↦ hR _ (h3 i hi)⟩⟩
  slots t ht := ⟨(h.slots t ht).1, fun c hc ↦ ⟨((h.slots t ht).2 c hc).1.of_agree fun i hi ↦ hd _ (((h.slots t ht).2 c hc).2 i hi), fun i hi ↦ hR _ (((h.slots t ht).2 c hc).2 i hi)⟩⟩
  fit := h.fit
  wt k hk := ⟨(h.wt k hk).1, fun i hi o ho ↦ ⟨(hd _ ((h.wt k hk).2 i hi o ho).2).trans ((h.wt k hk).2 i hi o ho).1, hR _ ((h.wt k hk).2 i hi o ho).2⟩⟩

section
variable {K : Nat} [Host] {k : Nat} {y : Lay K} {rt : Runtime} {S S' T : Nat} {R : BitVec 64 → Prop} {stp : MachineState → Prop} {job : Job} {J : BitVec 64 → Prop} {e : DataMem}
  {tbs : Nat → BitVec 64} {cell : BitVec 64}

/-- **The claims share nothing.** -/
theorem folds_use (hj : JobIn k y rt S S' R job J e) : SlotUse T job.tasks J Slots.none (fun _ ↦ R) (outW y) (foldsQ y) e where
  apart c c' hc hc' ha q hW h := by
    obtain ⟨t, h1, h2, h3⟩ := hW
    have hn := hj.tasks
    have b1 := hc.2.1
    have b2 := hc'.2.1
    rcases h with ⟨t', h1', h2', h3'⟩ | h
    · have := outA_apart hj.outNw (by omega) (by omega) h3 h3'
      rcases ha with ha | ha <;> omega
    · exact absurd h3 ((hj.read q h).2 t (by omega))
  mine _ _ _ _ _ _ h := h.elim
  sub _ _ _ h := h.elim
  slot _ _ _ h := h.elim
  frame c bs d d' hc hQ hd := by
    refine FoldsAt.agree hQ (fun u hu i hi ↦ hd _ (.inl ⟨.inr ⟨c.start + u, Nat.le_add_right _ _, by omega, inRange_of_lt _ hi⟩, id⟩)) fun b hb i hi ↦
      hd _ (.inr ⟨b, hb, List.not_mem_nil, inRange_of_lt _ hi⟩)
  blocks _ _ _ _ := rfl
  keep _ _ _ _ _ _ := trivial
  init _ _ := ⟨rfl, trivial⟩

/-- **Each claim's confined walk**, with its groups' `BitFold`s, for a copy of the code whose walk is `walk`. -/
theorem claims_of (walk : ∀ x : Ctx K, x.Ok → x.stp = stp → x.Go (Done x) (x.y.segsN x.start (x.stop - x.start)) [] ⟨x.m0, Host.addrOf (k + 0)⟩)
    (hj : JobIn k y rt S S' R job J e) :
    ClaimRunSlots rt S T tbs False job cell J Slots.none (fun _ ↦ R) (outW y) (foldsQ y) (fun c ↦ y.segsN c.start (c.stop - c.start)) stp e := by
  intro c hc m ks hpre hg _ hJ _ he _ _
  obtain ⟨p1, p2, p3, p4, p5, p6, -, -, -, p10⟩ := hpre
  have hn := hj.tasks
  have hle := hc.2.1
  have hR : ∀ q, R q → m.dmem.get? q = e.get? q := fun q hq ↦ he q ⟨.inl hq, id⟩
  have wout : ∀ q, outW y c q → J q ∧ ¬ HeapGot q ∧ ¬ R q := fun q ⟨t, h1, h2, h3⟩ ↦
    ⟨(hj.out t (by omega) q h3).1, (hj.out t (by omega) q h3).2, fun h ↦ (hj.read q h).2 t (by omega) h3⟩
  let x : Ctx K := ⟨y, rt, S, S', m, tbs c.worker, c.start, c.stop, RdNum False (tbs c.worker) R, outW y c, stp⟩
  have hR' : ∀ q, x.R q → R q := fun q hq ↦ hq.elim id fun h ↦ h.1.elim
  have hx : x.Ok := {
    stack := p4, room := hj.room, budget := hj.budget, df := p10, align := p5, rdi := p1.trans hj.data, rsi := p2, rdx := p3, lt := hc.1,
    le := by show c.stop ≤ y.gs.length; omega
    lay := hj.lay.agree (fun _ h ↦ .inl h) hR
    got := hg
    fix := fun q hq ↦ by
      refine ⟨fun hs ↦ ?_, fun hw ↦ hq.elim (fun h ↦ (wout q hw).2.2 (hR' q h)) (wout q hw).2.1⟩
      rcases hq with h | ⟨l, hl, -, h⟩
      · exact p6 q hs (hj.read q (hR' q h)).1
      · obtain ⟨h1, h2⟩ := (Sym.inRange_iff (hg.1 l hl).2).1 h
        obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
        exact hg.2 _ hs l hl i hi (BitFold.start_in (by decide))
    wstk := fun q hq hs ↦ p6 q hs (wout q hq).1
    outNw := hj.outNw
    out := fun t h1 h2 ↦ ⟨fun i hi ↦ hJ _ (hj.out t (by have : t < c.stop := h2; omega) _ (inRange_of_lt _ hi)).1, fun i hi ↦ ⟨t, h1, h2, inRange_of_lt _ hi⟩⟩ }
  rw [Slots.wr_none, hj.entry]
  refine AllocGo.mono (fun _ _ _ ↦ ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩) (fun bs st h ↦ ?_) _ _ _ (walk x hx rfl)
  exact ⟨h.pc, h.rsp, h.regs, h.df, by rw [Slots.done_none]; exact h.folds, fun _ h ↦ absurd h List.not_mem_nil⟩

variable {off : Nat} {wp : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop}
  {out : Int64} {J₀ I : MachineState → Prop}

/-- Where the job's bytes lie: mapped, off what the pool and the runtime own, and the output not in what the dispatch keeps fixed. -/
@[expose] def JobPlace {K : Nat} (y : Lay K) (D : Disp) (J : BitVec 64 → Prop) : Prop :=
  (∀ q, J q → (D.m.dmem.get? q).isSome) ∧
    (∀ q, J q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧ OffRt D.σ D.T D.tbs D.off D.lines q) ∧
    ∀ t < y.gs.length, ∀ q, InRange (y.outA t) 56 q → ¬ D.Fixed q

/-- The job's memory does not name the cause of a refusal. -/
theorem JobIn.because (h : JobIn k y rt S S' R job J e) (short : Prop) : @JobIn K (Host.because short) k y rt S S' R job J e :=
  @JobIn.mk K (Host.because short) _ _ _ _ _ _ _ _ _ h.data h.entry h.tasks h.room h.budget h.lay h.outNw h.read h.out

/-- **The folds' dispatch**: a claim stops, or the site is at `out` in a state of `I`, the wait over, and group `t`'s place in the output holds the `BitFold` of the group's
row; the blocks are those that the claims kept (`SlotReal`). -/
theorem dispatch_of (hd : DrainSpecMachine rt S cell off) (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stp)
    {N : Host → MachineState → Prop} (hok : ∀ short, StopsOk (orCause N stp short)) (hN : ∀ st, DrainStop (orCause N stp) st → stp st)
    (claims : ∀ short, @ClaimRunSlots (Host.because short) rt S T tbs False job cell J Slots.none (fun _ ↦ R) (outW y) (foldsQ y) (fun c ↦ y.segsN c.start (c.stop - c.start)) (orCause N stp short) m.dmem)
    (hj : JobIn k y rt S S' R job J m.dmem)
    (hJ : ∀ stk mem, JobPlace y (dispOf rt S T tbs off job cell σ lines 0 m slot priv stp stk mem) J) (hhu : HoleUnmapped m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ stp st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ γ, SlotReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stp (fun _ ↦ 0) m.dmem) False False Slots.none (outW y) (foldsQ y) γ st.data.dmem) ∧
      ∀ t < y.gs.length, ∃ T N, FoldAt st.data.dmem (y.outA t) (y.row t) T N) o := by
  refine (ClaimRunSlots.dispatch hd hA hok claims (folds_use hj) (fun stk mem ↦ ?_) hhu fun h ↦ h.elim).mono fun st h ↦
    h.imp (hN st) fun ⟨h1, h2, h3, γ, h4⟩ ↦ ⟨h1, h2, h3, ⟨γ, h4⟩, fun t ht ↦ ?_⟩
  · obtain ⟨P1, P2, P3⟩ := hJ stk mem
    have hn := hj.tasks
    refine ⟨P1, P2, fun c q _ hq ↦ .inl (hj.read q hq).1, fun c q hc ⟨t, h1, h2, h3⟩ ↦ ?_⟩
    have h4 : c.stop ≤ job.tasks := hc.2.1
    exact ⟨(hj.out t (by omega) q h3).1, P3 t (by omega) q h3⟩
  · obtain ⟨cs, gs, hti, hQ, -, -⟩ := h4.out
    obtain ⟨c, hc, h5, h6⟩ := tiles_cover hti (Nat.zero_le t) (show t < job.tasks by rw [hj.tasks]; exact ht)
    obtain ⟨tn, -, h7, -⟩ := hQ c hc
    have := h7 (t - c.start) (by omega)
    rw [show c.start + (t - c.start) = t by omega] at this
    exact ⟨_, _, this⟩

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds
