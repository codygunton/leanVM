module

public import ProverAsm.Whir.Rec.Sparse.FillBody
public import ProverAsm.Whir.Rec.Sparse.Job
public import ProverAsm.Whir.Rec.Sparse.Site63
public import ProverX64V3Clmul.Whir.SumStrips.Run
public import ProverAsm.Whir.Rec.Sparse.Kept
public import ProverAsm.Runtime.X64.ClaimEnds
import ProverX64V3Clmul.Whir.SumStrips.Base
import ProverAsm.Whir.Open.Calls.Body
import ProverAsm.Heavy

/-!
# The sparse arm: the last passes are a job of the body (x86-64)

- `sumA`: where the closure finds its data. `sum_src_congr`: what it finds does not change when the bytes that it reads stay.
- `sumRo`: the read-only data of the job. `SumHeld`: what the body holds for it. `sum_bytes`: its bytes are the body's. `sum_body`: the job.
- `sumCalls`: its claims' calls of `malloc` and the state in which a failure of each is reported.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Whir.Open (FrLow itAt Lead own_live own_eq AllocBody SiteRo)
open ProverX64V3Clmul.Whir.SumStrips
open ProverX64V3Clmul.Whir.Chunks (TabAt)
open LeanVM.Protocol.KeccakHash (wordBytes)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **Where the closure finds its data** in the recursive prover's frame: the marks at `o`, the first pass's buffer at `v`, the plan at `p`, its ends at `e`, the table at `b`. -/
def sumA (m0 : MachineData) (o v p e b : BitVec 64) : SumAt where
  env := fr m0 3136
  rowsP := fr m0 456
  stripP := fr m0 600
  occV := fr m0 376
  stageV := fr m0 336
  keepP := fr m0 2088
  kP := fr m0 840
  lay := fr m0 288
  repP := fr m0 552
  keptP := fr m0 744
  winP := fr m0 2096
  kl := fr m0 840
  planV := fr m0 256
  endsV := fr m0 136
  occB := o
  stageB := v
  planB := p
  endsB := e
  kept := b

/-- The read-only data of the last passes. -/
def sumTabs : List (Label × List UInt8) := [(".LCPI695_0", tab32), (".LCPI689_0", over0), (".LCPI689_1", over1), (".LCPI689_2", over2)]

def sumRo [Kraken.Labels] : List (BitVec 64 × Nat) := sumTabs.map fun t ↦ (addrOf t.1, t.2.length)

/-- The `malloc` calls of the last passes' claims, whose closure is at `ks`. -/
def sumCalls [Host] (ks : Nat) : List LibSite := [.c "malloc" (Host.addrOf (ks + 28)) VecExit, .c "malloc" (Host.addrOf (ks + 116)) VecExit]

/-- **The held blocks of the last passes**: the marks, the first pass's buffer, the plan, its ends, and the table that they fill. -/
structure SumHeld (own : List (BitVec 64 × Nat)) (D : SumData) (o v p e b : BitVec 64) : Prop where
  occ : Held own o D.occ.size
  stage : Held own v (24 * D.stage.size)
  plan : Held own p (16 * D.steps.flatten.length)
  ends : Held own e (8 * (D.steps.length + 1))
  kept : (b, 24 * D.keep) ∈ own
  ne : b ≠ o ∧ b ≠ v ∧ b ≠ p ∧ b ≠ e
  planWrap : NoWrap p (16 * D.steps.flatten.length)

/-- The words of the frame that the closure reads. -/
def sumWs (m0 : MachineData) (D : SumData) (o v p e b : BitVec 64) : List (Nat × Nat) :=
  [(456, 2 ^ D.k), (600, 16), (2088, 2 ^ D.k * 1024), (840, D.k), (552, 2 ^ D.R), (744, b.toNat), (2096, 1024), (376 + 8, o.toNat), (376 + 16, D.occ.size), (336 + 8, v.toNat), (336 + 16, D.stage.size),
    (256 + 8, p.toNat), (256 + 16, D.steps.flatten.length), (136 + 8, e.toNat), (136 + 16, D.steps.length + 1), (288, (fr m0 840).toNat), (288 + 8, (fr m0 256).toNat), (288 + 16, (fr m0 136).toNat)]

/-- The ranges of the frame that the closure reads. -/
def sumFr : List (Nat × Nat) := [(3136, 80), (456, 8), (600, 8), (2088, 8), (840, 8), (552, 8), (744, 8), (2096, 8), (376, 24), (336, 24), (288, 24), (256, 24), (136, 24)]

end

public section

theorem sumTabs_mem : ∀ t ∈ sumTabs, t ∈ recTables ++ calleeTables := by decide +kernel

theorem sumTabs_align : tableAlign ".LCPI695_0" = 32 := by decide +kernel

theorem sumVt_mem : (sparseNttAVtableLabel, sumLabel) ∈ whirVtables := by decide +kernel

theorem sumCalls_exits [Host] (ks : Nat) : AllocExits (sumCalls ks) := fun s hs st h ↦ by
  simp only [sumCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> exact .inr h

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 s : MachineData} {own ts : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {F' : Nat} {o v p e b : BitVec 64} {D : SumData}

local notation "taken" => a.owned ++ a.psBufs.blocks

theorem sumRo_sub : ∀ r ∈ (sumRo : List (BitVec 64 × Nat)), r ∈ readOnly := fun r hr ↦ by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, sumTabs_mem t ht, rfl⟩))

/-- **The read-only data of the site.** -/
theorem siteRoS (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) : SiteRo S σ T pool wp tb cell sc taken a.ps m0 site63.vt (Kraken.label! sumLabel) := by
  have hm := sumVt_mem
  have hc := hE.pre.2.2.2.2.1
  have hv : VtableSlotAt m0.dmem (addrOf sparseNttAVtableLabel) vtableCall (Kraken.label! sumLabel) := hc.2.2.2.2.2.2.1 (sparseNttAVtableLabel, sumLabel) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
  have hsub : ∀ r ∈ [(addrOf sparseNttAVtableLabel, vtableCall + 8)], r ∈ readOnly := fun r hr ↦ by
    rw [List.mem_singleton.mp hr]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(sparseNttAVtableLabel, vtableCall + 8), List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)), rfl⟩, rfl⟩)))
  exact ⟨hI.inTaskOff, hI.inTaskGot, hI.inTaskRo, (ro_of hE hI).sub hsub, hv, hc.1.1.1⟩

/-- **The data stays** when the bytes that a claim reads stay. -/
theorem sum_src_congr [Kraken.Labels] {A : SumAt} {D : SumData} {d d' : DataMem} (h : SumSrc A D d) (hf : D.Fit) (e : ∀ q, sumRd A D q → d'.get? q = d.get? q) : SumSrc A D d' := by
  have at' : ∀ {a : BitVec 64} {n i : Nat}, i < n → InRange a n (a + BitVec.ofNat 64 i) := fun {a n i} hi ↦ inRange_lt' hi
  have w : ∀ {a : BitVec 64} {v : Nat}, (∀ q, InRange a 8 q → sumRd A D q) → WordAt d a 8 v → WordAt d' a 8 v := fun hr hw ↦ hw.of_agree fun i hi ↦ e _ (hr _ (at' hi))
  have bt : ∀ {a : BitVec 64} {bs : List UInt8}, (∀ q, InRange a bs.length q → sumRd A D q) → BytesAt d a bs → BytesAt d' a bs := fun hr hb i hi ↦ (e _ (hr _ (at' hi))).trans (hb i hi)
  have sub : ∀ {a : BitVec 64} {o n N : Nat} {q}, InRange (a + BitVec.ofNat 64 o) n q → o + n ≤ N → InRange a N q := fun hq hn ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  have hlay : ∀ x, InRange A.lay 24 x → sumRd A D x := fun x hx ↦ .inr (.inr (.inl ⟨A.lay, by simp, hx⟩))
  refine ⟨fun i v hi ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, ⟨w (fun x hx ↦ hlay x (sub (o := 0) (by rwa [show A.lay + BitVec.ofNat 64 0 = A.lay from BitVec.add_zero _]) (by omega))) h.lay.1, w (fun x hx ↦ hlay x (sub (o := 8) hx (by omega))) h.lay.2.1,
      w (fun x hx ↦ hlay x (sub (o := 16) hx (by omega))) h.lay.2.2⟩, bt (fun q hq ↦ .inr (.inr (.inr (.inl ?_)))) h.occ, fun i hi ↦ ?_, fun x hx ho c hc y hy ↦ bt (fun q hq ↦ .inr (.inr (.inr (.inr (.inl ?_))))) (h.stage x hx ho c hc y hy),
    bt (fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inl ?_)))))) h.plan, fun i hi ↦ w (fun x hx ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl (sub hx (by omega))))))))) (h.ends i hi), ⟨bt (fun q hq ↦ ?_) h.tab.1, h.tab.2⟩,
    ⟨bt (fun q hq ↦ ?_) h.over.1, bt (fun q hq ↦ ?_) h.over.2.1, bt (fun q hq ↦ ?_) h.over.2.2⟩⟩
  · have : i < 10 := (List.getElem?_eq_some_iff.mp hi).1
    exact w (fun q hq ↦ .inl (sub hq (by omega))) (h.env i v hi)
  · refine w (fun x hx ↦ .inr (.inl ⟨q.1, ?_, hx⟩)) (h.nums q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨h1, h2, h3⟩ := h.vecs q hq
    have hv : ∀ x, InRange q.1 24 x → sumRd A D x := fun x hx ↦ .inr (.inr (.inl ⟨q.1, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl <;> simp, hx⟩))
    exact ⟨fun i hi ↦ by rw [e _ (hv _ (at' hi))]; exact h1 i hi, w (fun x hx ↦ hv x (sub (o := 8) hx (by omega))) h2, w (fun x hx ↦ hv x (sub (o := 16) hx (by omega))) h3⟩
  · simpa using hq
  · rw [e _ (.inr (.inr (.inr (.inr (.inl (at' hi))))))]
    exact h.stageMap i hi
  · rw [eBytes_length] at hq
    have := at_lt hf hx hc hy
    exact sub hq (by omega)
  · rwa [show (planBytes D).length = 16 * D.steps.flatten.length from ?_] at hq
    unfold planBytes
    generalize D.steps.flatten = l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_append, kBytes_length, show (wordBytes x.1.toUInt64).length = 8 from NativeRustc.length_wordBytes _, List.length_cons]; omega
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq)))))))))

/-- **What the last passes read**: words of the frame, held blocks that are not their table, read-only data. -/
theorem sum_bytes (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1) (hh : SumHeld own D o v p e b) {q : BitVec 64} (hq : sumRd (sumA m0 o v p e b) D q) :
    (∃ r ∈ sumFr, InRange (fr m0 r.1) r.2 q) ∨ (InRegions own q ∧ ¬ InRange b (24 * D.keep) q) ∨ InRegions sumRo q := by
  have block : ∀ {x : BitVec 64} {n : Nat}, Held own x n → b ≠ x → InRange x n q → InRegions own q ∧ ¬ InRange b (24 * D.keep) q := fun {x n} hb hne hx ↦ by
    rcases hb with rfl | ⟨c, hc, rfl, hn⟩
    · exact absurd hx (Nat.not_lt_zero _)
    · have hx := Nat.lt_of_lt_of_le hx hn
      exact ⟨⟨_, hc, hx⟩, fun hv ↦ hne (congrArg Prod.fst (own_eq h hh.kept hc hv hx))⟩
  have fr' : ∀ {x n}, (x, n) ∈ sumFr → InRange (fr m0 x) n q → ∃ r ∈ sumFr, InRange (fr m0 r.1) r.2 q := fun hm hx ↦ ⟨_, hm, hx⟩
  have tab : ∀ {t}, t ∈ sumTabs → InRange (addrOf t.1) t.2.length q → InRegions sumRo q := fun hm hx ↦ ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, hx⟩
  rcases hq with hq | ⟨x, hb, hq⟩ | ⟨x, hb, hq⟩ | hq | hq | hq | hq | hq | hq | hq | hq
  · exact .inl (fr' (x := 3136) (by simp [sumFr]) hq)
  · simp only [sumA, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact .inl (fr' (by simp [sumFr]) hq)
  · simp only [sumA, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact .inl (fr' (by simp [sumFr]) hq)
  · exact .inr (.inl (block hh.occ hh.ne.1 hq))
  · exact .inr (.inl (block hh.stage hh.ne.2.1 hq))
  · exact .inr (.inl (block hh.plan hh.ne.2.2.1 hq))
  · exact .inr (.inl (block hh.ends hh.ne.2.2.2 hq))
  · exact .inr (.inr (tab (t := (".LCPI695_0", tab32)) (by simp [sumTabs]) hq))
  · exact .inr (.inr (tab (t := (".LCPI689_0", over0)) (by simp [sumTabs]) hq))
  · exact .inr (.inr (tab (t := (".LCPI689_1", over1)) (by simp [sumTabs]) hq))
  · exact .inr (.inr (tab (t := (".LCPI689_2", over2)) (by simp [sumTabs]) hq))

/-- The bytes that the last passes read are as at the cut in a state that the code reaches with writes to its stack and `IN_TASK`. -/
theorem sum_same (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hro : RoAt S σ T pool wp tb cell sc taken a.ps m0 sumRo) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1) (L : Lead m0 F' tb m1 s) (hF : F' ≤ S)
    (hf : FrSame m0 recFrame frN [] m1.dmem s.dmem) (hh : SumHeld own D o v p e b) {q : BitVec 64} (hq : sumRd (sumA m0 o v p e b) D q) : s.dmem.get? q = m1.dmem.get? q := by
  rcases sum_bytes h hh hq with ⟨r, hr, hx⟩ | ⟨hx, -⟩ | hx
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    refine hf.fr (o := r.1) (n := r.2) rfl ?_ i hi
    simp only [sumFr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact L.same _ (own_off H h hF hx)
  · refine L.same _ fun hy ↦ hy.elim (fun hy ↦ (hro.now H h hx).2.2.2.2.2 (H.stkR.mpr ?_)) fun hy ↦ (hro.free _ hx).2.2.2 hy
    have := H.rsp
    unfold FrLow at hy
    omega

/-- **The last passes are a job of the body**, in a state `s` that the code reaches from the cut `m1` with writes to its stack and `IN_TASK` only. `src`: what the closure finds at the cut. -/
theorem sum_body {ks kr T' : Nat} {stop : MachineState → Prop} (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hro : RoAt S σ T pool wp tb cell sc taken a.ps m0 sumRo) (hpf : Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure3.code ks)
    (hpr : Placed ProverX64V3Clmul.Whir.Closure3Closure0.code kr) (hb : 992 + rt.budget ≤ Sd) (hstop : ∀ st, ClaimNull (sumCalls ks) st → stop st) (hS : recFrame + 8 ≤ S)
    (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1) (hh : SumHeld own D o v p e b) (hfit : D.Fit) (src : SumSrc (sumA m0 o v p e b) D m1.dmem)
    (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hf : FrSame m0 recFrame frN [] m1.dmem s.dmem) :
    AllocBody site63 rt T' sc.tbs cell m0 recFrame Sd own sumRo ⟨fr m0 3136, addrOf site63.vt, 64, Kraken.label! sumLabel⟩ (sumBytes (sumA m0 o v p e b) D) (fun _ ↦ sumRd (sumA m0 o v p e b) D) (sumW (sumA m0 o v p e b) D)
      (elemEff b (24 * D.keep) (sumW (sumA m0 o v p e b) D) D.new) (fun d ↦ SumInv (sumA m0 o v p e b) D d ∧ GotApart b (24 * D.keep)) (fun _ ↦ 4) (InRange b (24 * D.keep)) stop s := by
  have hrf : recFrame = 7816 := rfl
  have hr := H.rsp
  have hst := own_live h hh.kept
  have hk63 : 24 * D.keep < 2 ^ 63 := hst.2.2.2.1
  have hK : 24 * D.keep ≤ 18446744073709551616 := by omega
  have hkp : 0 < D.keep := Nat.mul_pos (Nat.two_pow_pos _) (by decide)
  have fn : ∀ x, x ≤ recFrame → (fr m0 x).toNat = (rspOf m0).toNat - recFrame + x := fun x hx ↦ by
    unfold fr
    rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
  have nw : ∀ x n, x + n + 48 ≤ recFrame → NoWrap (fr m0 x) n := fun x n hx ↦ by unfold NoWrap; rw [fn x (by omega)]; omega
  have frb : ∀ {q}, (∃ r ∈ sumFr, InRange (fr m0 r.1) r.2 q) → FrLow m0 recFrame q ∧ ∀ x ∈ site63.frW, ¬ InRange (rspOf m0 - BitVec.ofNat 64 recFrame + BitVec.ofNat 64 x.1) x.2 q := fun {q} ⟨r, hr', hx⟩ ↦ by
    have hb : 100 ≤ r.1 ∧ r.1 + r.2 + 48 < recFrame := by
      simp only [sumFr, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [inRange_iff (nw _ _ (by omega)), fn _ (by omega)] at hx
    refine ⟨by unfold FrLow; omega, fun x hx' hy ↦ ?_⟩
    have hx'' : x = (16, 8) := by simpa [site63] using hx'
    subst hx''
    have hy : InRange (fr m0 16) 8 q := hy
    rw [inRange_iff (nw _ _ (by decide)), fn _ (by decide)] at hy
    omega
  have cls : ∀ {q}, sumBytes (sumA m0 o v p e b) D q → FrLow m0 recFrame q ∨ InRegions own q ∨ InRegions sumRo q := fun hq ↦ by
    rcases hq with hq | hq
    · rcases sum_bytes h hh hq with hx | ⟨hx, -⟩ | hx
      · exact .inl (frb hx).1
      · exact .inr (.inl hx)
      · exact .inr (.inr hx)
    · exact .inr (.inl ⟨_, hh.kept, hq⟩)
  have sep : ∀ {q}, InRange b (24 * D.keep) q → ¬ sumRd (sumA m0 o v p e b) D q := fun {q} hv hq ↦ by
    rcases sum_bytes h hh hq with hx | ⟨-, hx⟩ | hx
    · refine h.own_stk H hh.kept hv (H.stkR.mpr ?_)
      have := (frb hx).1
      unfold FrLow at this
      omega
    · exact hx hv
    · obtain ⟨y1, y2, y3, y4, -, -⟩ := hro.now H h hx
      obtain ⟨c1, c2, -, -⟩ := hro.free _ hx
      rcases h.own_src hh.kept hv with (hy | hy | ⟨i, hi, hy⟩) | ⟨r, hr', hy⟩
      · exact c1 hy
      · rw [← y1] at hy
        exact not_none_of_some y2 hy
      · obtain ⟨r, hr', hy⟩ := line_region hi hy
        exact c2 ⟨r, List.mem_append_left _ hr', hy⟩
      · exact c2 ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr'), hy⟩
  have gots : GotApart b (24 * D.keep) := by
    have hL : Lent S 8 a.ps own m0 m1 [(b, 24 * D.keep)] := fun r hr ↦ by
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨hst.2.1, fun q hq ↦ ⟨.inr (.inr ⟨_, hh.kept, hq⟩), fun hs ↦ h.own_stk H hh.kept hq (stk_ret H (h.callee_ret H (by omega) (by omega) hs))⟩⟩
    exact ((hL.regions H h (by omega) (by omega) (by omega) (fun r hr h0 ↦ by
      obtain rfl := List.mem_singleton.mp hr
      exact absurd (show 24 * D.keep = 0 from h0) (by omega)) (List.pairwise_singleton _ _)).1 _ List.mem_cons_self).2.2
  have he : ∀ c d, sumEff (sumA m0 o v p e b) D c d = writeBytes d b (fun x ↦ if sumW (sumA m0 o v p e b) D c (b + BitVec.ofNat 64 x) then (D.new (x / 24)).toBytes.getD (x % 24) 0 else (d.get? (b + BitVec.ofNat 64 x)).getD 0) (24 * D.keep) := fun c d ↦ by
    unfold ProverX64V3Clmul.Whir.SumStrips.sumEff
    rfl
  have hWv : ∀ c q, sumW (sumA m0 o v p e b) D c q → (q - b).toNat < 24 * D.keep := fun _ _ hq ↦ hq.1
  have hrun := ProverX64V3Clmul.Whir.SumStrips.sumStripsRun ks kr hpf hpr rt Sd T' sc.tbs False (addrOf site63.vt) cell (sumA m0 o v p e b) D stop hb hstop
  refine ⟨rfl, rfl, (by decide : 0 < 64), (by decide : 64 < 2 ^ 62), fun q hq ↦ ?_, fun c q hq ↦ .inl hq, fun c q hq ↦ ⟨.inr hq.1, hq.1⟩, fun q hq ↦ ⟨_, hh.kept, hq⟩,
    ClaimRunAlloc.elem (b := b) (K := 24 * D.keep) (W := sumW (sumA m0 o v p e b) D) (new := D.new) (eff := ProverX64V3Clmul.Whir.SumStrips.sumEff (sumA m0 o v p e b) D) hK hWv he hrun, ?_, fun c c' _ _ hap q hq ↦ ⟨fun hq' ↦ ?_, sep hq.1⟩, fun c d hd hm ↦ ⟨⟨hfit, ?_, ?_, fun i hi ↦ ?_, fun q hq ↦ sep hq⟩, gots⟩⟩
  · rcases hq with hq | hq
    · rcases sum_bytes h hh hq with hx | ⟨hx, -⟩ | hx
      · exact .inl ⟨(frb hx).1, fun ⟨x, hx1, hx2⟩ ↦ (frb hx).2 x hx1 hx2⟩
      · exact .inr (.inl hx)
      · exact .inr (.inr hx)
    · exact .inr (.inl ⟨_, hh.kept, hq⟩)
  · refine elem_conf hK hWv fun c i hi ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
    · exact cell_off H h hro (by omega) (.inr (.inl ⟨_, hh.kept, hq.1⟩)) (inRange_lt' hi)
    · exact cell_off H h hro (by omega) (cls (.inl hq)) (inRange_lt' hi)
  · have h1 := hq.2
    have h2 := hq'.2
    rcases hap with hap | hap <;> omega
  · have hNW : ∀ {x : BitVec 64} {n : Nat}, Held own x n → 0 < n → NoWrap x n := fun hb h0 ↦ by
      obtain ⟨c, hc, rfl, hn⟩ := hb.resolve_left (by omega)
      have := (own_live h hc).2.1
      unfold NoWrap at this ⊢
      omega
    have tw : ∀ t ∈ sumTabs, NoWrap (addrOf t.1) t.2.length := fun t ht ↦ (hro.off (addrOf t.1, t.2.length) (List.mem_map.mpr ⟨t, ht, rfl⟩)).1.1
    have hR : 0 < 2 ^ D.R := Nat.two_pow_pos _
    have hk0 : 0 < 2 ^ D.k := Nat.two_pow_pos _
    refine ⟨nw 3136 80 (by decide), fun x hx ↦ ?_, fun x hx ↦ ?_, hNW hh.occ (by rw [hfit.occ]; exact Nat.mul_pos hR hk0), hNW hh.stage (by rw [hfit.stage]; exact Nat.mul_pos (by decide) (Nat.mul_pos hR (Nat.mul_pos hk0 (by decide)))), hh.planWrap, hNW hh.ends (by omega),
      ⟨tw (".LCPI689_0", over0) (by simp [sumTabs]), tw (".LCPI689_1", over1) (by simp [sumTabs]), tw (".LCPI689_2", over2) (by simp [sumTabs])⟩, hst.2.2.2.2.2⟩
    · simp only [sumA, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact nw _ 8 (by decide)
    · simp only [sumA, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact nw _ 24 (by decide)
  · exact sum_src_congr src hfit fun q hq ↦ (hd q (.inl hq)).trans (sum_same H hro h L hF hf hh hq)
  · exact hm _ (.inr (inRange_lt' hi))

end

#guard_axioms sum_body
#guard_axioms siteRoS
#guard_axioms sumCalls_exits

end

end ProverAsm.Whir.Rec.Sparse
