module

public import ProverAsm.Bus.X64.Balance.Trees.Calls
import ProverAsm.Bus.X64.Balance.Leaves.Image
import ProverAsm.Bus.X64.Balance.Site
import ProverAsm.Bus.X64.LayoutOf.Bounds
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# What `prove_products_with` asks, at its call in `prove_balance` (x86-64)

`products_call`: the callee's entry condition from the body's state. The regions that the callee gets are the body's own (`Lent`): two parts of its frame, the `ProverState`, held blocks. What the callee only reads is what the call itself only reads (`roAt_entry`).
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open LeanVM.Protocol.Compile (Sponge)

set_option Elab.async false

@[expose] public section

/-- The regions of the call: the result's place, the three trees, the `ProverState` and its blocks, the trees' blocks. -/
def lentRs (c : Call) (tk : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := (bf c.m0 1392, 96) :: (bf c.m0 272, 288) :: (balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ tk)

/-- The constants that the callee reads. -/
def prodRo [Kraken.Labels] : List (BitVec 64 × Nat) := tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ tableRegions productsRodata

/-- What its jobs read. -/
def jobRo [Kraken.Labels] : List (BitVec 64 × Nat) := tlsIndexRegions [addrOf workerIdTlsIndexLabel] ++ vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables))

end

public section

theorem inRange_one {a q : BitVec 64} (h : InRange a 1 q) : q = a := by
  unfold InRange at h
  have h0 : q - a = 0#64 := BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega)
  rw [← BitVec.sub_add_cancel q a, h0, BitVec.zero_add]

theorem inRegions_mono {rs rs' : List (BitVec 64 × Nat)} {q : BitVec 64} (h : ∀ r ∈ rs, r ∈ rs') (hq : InRegions rs q) : InRegions rs' q := hq.imp fun _ ⟨h1, h2⟩ ↦ ⟨h _ h1, h2⟩

section
variable [Kraken.Labels]

theorem mem_tables {r : BitVec 64 × Nat} (h : r ∈ tableRegions productsRodata) : r ∈ roRs := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_append_right _ ht, rfl⟩))

omit [Kraken.Labels] in
theorem mem_vts {v : Label × Label} (h : v ∈ gkrVtables ++ fillEqVtables) : v ∈ balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables :=
  (List.mem_append.mp h).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))) fun h ↦ List.mem_append_right _ h

theorem mem_vt {r : BitVec 64 × Nat} (h : r ∈ vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables))) : r ∈ roRs := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨v, mem_vts hv, rfl⟩, rfl⟩)

theorem prodRo_sub : ∀ r ∈ prodRo, r ∈ roRs ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] := fun r hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain rfl := List.mem_singleton.mp hr
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
    · exact List.mem_append_right _ hr
  · exact List.mem_append_left _ (mem_tables hr)

theorem jobRo_sub : ∀ r ∈ jobRo, r ∈ roRs ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] := fun r hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · obtain rfl := List.mem_singleton.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact List.mem_append_left _ (mem_vt hr)

theorem prodRo_pos : ∀ r ∈ prodRo, 0 < r.2 := fun r hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain rfl := List.mem_singleton.mp hr
      show 0 < 16
      decide
    · obtain rfl := List.mem_singleton.mp hr
      show 0 < TranscriptTier.rcSize
      decide +kernel
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact of_decide_eq_true (List.all_eq_true.mp (show (productsRodata.all fun t ↦ decide (0 < t.2.length)) = true by decide +kernel) t ht)

theorem jobRo_pos : ∀ r ∈ jobRo, 0 < r.2 := fun r hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · obtain rfl := List.mem_singleton.mp hr
    show 0 < 16
    decide
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hw
    exact Nat.succ_pos _

end

section
variable [Host] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own tk : List (BitVec 64 × Nat)} {m : MachineData} {sp : Sponge}

/-- **The regions are the body's own.** -/
theorem lent_of (hE : AtEntry c) (b : Body c σ' lines own 8 m) (hS : 2464 ≤ c.S) (ho : ∀ x ∈ c.a.ps.heap.blocks ++ tk, x ∈ own) (hnd : (c.a.ps.heap.blocks ++ tk).Nodup) :
    Lent c.S (c.S - 2464) (balancePs c.m0) own c.m0 m (lentRs c tk) ∧ (∀ r ∈ lentRs c tk, 0 < r.2) ∧ (lentRs c tk).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have H := hE.home
  have h := b.call
  have hSr : c.S - 2464 + 2464 ≤ c.S := by omega
  have hps : NoWrap (balancePs c.m0) 288 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := hE.call.pre
    exact (hreg.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).1.1
  have fr : ∀ {o n : Nat}, 0 < n → o + n ≤ 2408 → NoWrap (bf c.m0 o) n ∧ ∀ q, InRange (bf c.m0 o) n q → (Mine c.S (balancePs c.m0) own c.m0 q ∧ ¬ scratchRet m (c.S - 2464) q) ∧ ¬ InRange (balancePs c.m0) 288 q ∧ ¬ InRegions own q := fun hn hon ↦ by
    obtain ⟨f, d⟩ := b.seen_frame (n := c.S - 2464) hE hSr hn hon
    exact ⟨f.off.1, fun q hq ↦ ⟨⟨(d q hq).2.2, fun hx ↦ not_both_of_apart f.off.2 f.off.1 (b.stack_wrap hE hSr) hq hx⟩, (d q hq).1, (d q hq).2.1⟩⟩
  obtain ⟨w1, d1⟩ := fr (o := 1392) (n := 96) (by decide) (by decide)
  obtain ⟨w2, d2⟩ := fr (o := 272) (n := 288) (by decide) (by decide)
  have hL : Lent c.S (c.S - 2464) (balancePs c.m0) own c.m0 m (lentRs c tk) := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨w1, fun q hq ↦ (d1 q hq).1⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨w2, fun q hq ↦ (d2 q hq).1⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hps, fun q hq ↦ ⟨.inr (.inl hq), fun hx ↦ H.stk_blocks (stk_ret H (h.callee_ret H (by decide) hSr hx)) ⟨_, List.mem_cons_self, hq⟩⟩⟩
    · exact ⟨(own_live h (ho r hr)).2.1, fun q hq ↦ ⟨.inr (.inr ⟨r, ho r hr, hq⟩), fun hx ↦ h.own_stk H (ho r hr) hq (stk_ret H (h.callee_ret H (by decide) hSr hx))⟩⟩
  have hpos : ∀ r ∈ lentRs c tk, 0 < r.2 := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · show 0 < 96; decide
    rcases List.mem_cons.mp hr with rfl | hr
    · show 0 < 288; decide
    rcases List.mem_cons.mp hr with rfl | hr
    · show 0 < 288; decide
    · exact (own_live h (ho r hr)).2.2.2.2.1
  have ap : ∀ {r r' : BitVec 64 × Nat}, r ∈ lentRs c tk → r' ∈ lentRs c tk → (∀ q, InRange r.1 r.2 q → ¬ InRange r'.1 r'.2 q) → Apart r.1 r.2 r'.1 r'.2 := fun hr hr' hd ↦ Fragment.apart_of_disjoint (hpos _ hr) (hpos _ hr') (hL _ hr).1 (hL _ hr').1 hd
  refine ⟨hL, hpos, List.pairwise_cons.mpr ⟨fun x hx ↦ ap List.mem_cons_self (List.mem_cons_of_mem _ hx) fun q hq hq' ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ap (List.mem_cons_of_mem _ List.mem_cons_self) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) fun q hq hq' ↦ ?_,
    List.pairwise_cons.mpr ⟨fun x hx ↦ ap (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) fun q hq hq' ↦ h.own_ps H (ho x hx) hq' hq, ?_⟩⟩⟩⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · have a1 := bf_range hE (by omega) (by omega) hq
      have a2 := bf_range hE (by omega) (by omega) hq'
      omega
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (d1 q hq).2.1 hq'
    · exact (d1 q hq).2.2 ⟨x, ho x hx, hq'⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact (d2 q hq).2.1 hq'
    · exact (d2 q hq).2.2 ⟨x, ho x hx, hq'⟩
  · exact hnd.imp_of_mem fun {x y} hx hy hne ↦ ap (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))) fun q hq hq' ↦
      hne (own_eq h (ho x hx) (ho y hy) hq hq')

/-- A tree whose leaves are in a live block has at most `2 ^ 56` of them. -/
theorem depth_small {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData} {p : BitVec 64} {b : LeavesBufs} {l : LeafVecs} (hR : RtPre rt S σ m) (h : LeavesAt m.dmem p b l) (hb : ∀ x ∈ b.blocks, x ∈ σ.live) :
    LeanVM.log2Ceil l.values.length ≤ 56 := by
  obtain ⟨⟨⟨⟨cap, c1, -, -, hle, -⟩, -⟩, c2⟩, -⟩ := h
  have e : cap = b.values.2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt c1).2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt c2).2
  refine ProverAsm.Bus.X64.LayoutOf.log2Ceil_le_of_le ?_
  rcases Nat.eq_zero_or_pos b.values.2 with h0 | h0
  · omega
  have h1 : 24 * b.values.2 < 2 ^ 56 := (hR.2.2.1.2.2 _ (hb (b.values.1, 24 * b.values.2) (List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true (by simp only; omega)⟩))).2.2.2.1
  omega

/-- **The entry of `prove_products_with`**, from the body's state at the call. -/
theorem products_call (hE : AtEntry c) (b : Body c σ' lines own 8 m) (hS : 2464 ≤ c.S) {g : ProductsArgs} (hps : g.ps = { c.a.ps with sponge := sp }) (hsent : Sent c c.a.ps.heap.proof sp [] σ' m) (ho : ∀ x ∈ c.a.ps.heap.blocks ++ g.taken, x ∈ own)
    (hnd : (c.a.ps.heap.blocks ++ g.taken).Nodup) (hdi : reg m .rdi = bf c.m0 1392) (hsi : reg m .rsi = bf c.m0 272) (hdx : reg m .rdx = balancePs c.m0)
    (hlv : ∀ t : Fin 3, LeavesAt m.dmem (off (bf c.m0 272) (leavesBytes * t.val)) (g.bufs t) (g.leaves t) ∧ LeavesOf (g.P t) g.D (g.leaves t)) (hD : g.D = LeanVM.log2Ceil (g.leaves 0).values.length) (hroot : rootOf g.D (g.P 1) = rootOf g.D (g.P 0))
    (hruns : ∀ t, ∀ r ∈ (g.leaves t).ones, r.2 ≤ 2 ^ g.D) :
    ProductsCall c.rt (c.S - 2464) σ' c.T c.pool c.wp c.tb c.cell { c.sc with lines := lines } g m := by
  have H := hE.home
  have h := b.call
  have hSr : c.S - 2464 + (2456 + 8) ≤ c.S := by omega
  have hf : 8 ≤ 2456 + 8 := by decide
  have h48 : 48 ≤ c.S := by omega
  have htb := hE.call.tbs
  have hto := taskOff_entry hE
  obtain ⟨hL, hpos, hpw⟩ := lent_of hE b hS ho hnd
  have R0 : RoAt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 (roRs ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) := roAt_append (roAt_entry hE) hE.rc.1
  have R := R0.sub prodRo_sub
  have J := R0.sub jobRo_sub
  obtain ⟨t1, t2, t3, t4, t5⟩ := h.task_now H hto.reads hf hSr
  have hrs : g.regions m = lentRs c g.taken := by
    unfold ProductsArgs.regions PsArgs.regions
    rw [hdi, hsi, hdx, hps]
    rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hps0, htab0, hvt0, -, -, -, -, -, -, -, -, -, hti0, htw0, -⟩ := hE.call.pre
  -- The dispatcher's `IN_TASK`.
  have taskOff : OffStack m (c.S - 2464) (c.tb + addrOf inTaskDtpoffLabel) 1 := offStack_of H h hf hSr (show (c.tb + addrOf inTaskDtpoffLabel).toNat + 1 ≤ 2 ^ 64 from (c.tb + addrOf inTaskDtpoffLabel).isLt) (fun q hq ↦ inRange_one hq ▸ t3) fun h ↦ absurd h (by decide)
  have h0 : ∀ r ∈ lentRs c g.taken, r.2 = 0 → Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 (c.S - 2464)) (c.S - 2464 + 8) := fun r hr e ↦ absurd (hpos r hr) (by omega)
  have regT : Regions σ' m (c.S - 2464) (lentRs c g.taken ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)]) := by
    have hr := hL.regions H h h48 hf hSr h0 hpw
    refine ⟨fun r hr' ↦ (List.mem_append.mp hr').elim (hr.1 r) fun hr' ↦ ?_, List.pairwise_append.mpr ⟨hr.2, List.pairwise_singleton _ _, fun r hr' r' hr2 ↦ ?_⟩⟩
    · obtain rfl := List.mem_singleton.mp hr'
      exact ⟨taskOff, fun i hi ↦ by
        have e : off (c.tb + addrOf inTaskDtpoffLabel) i = c.tb + addrOf inTaskDtpoffLabel := inRange_one (inRange_lt' hi)
        rw [e]
        exact t2, hto.got⟩
    · obtain rfl := List.mem_singleton.mp hr2
      exact Fragment.apart_of_disjoint (hpos r hr') Nat.zero_lt_one (hL r hr').1 taskOff.1 fun q hq hq' ↦ (hL.now H h h48 ⟨r, hr', hq⟩).2.2.2.2.1 (inRange_one hq')
  -- A region and a constant are apart.
  have roAp : ∀ {ts : List (BitVec 64 × Nat)}, RoAt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 ts → (∀ t ∈ ts, 0 < t.2) → ∀ r ∈ lentRs c g.taken ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)], ∀ t ∈ ts, Apart r.1 r.2 t.1 t.2 := fun Rt hp r hr t ht ↦ by
    refine Fragment.apart_of_disjoint ?_ (hp t ht) (regT.1 r hr).1.1 (Rt.off t ht).1.1 fun q hq hq' ↦ ?_
    · exact (List.mem_append.mp hr).elim (hpos r) fun hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact Nat.zero_lt_one
    · rcases List.mem_append.mp hr with hr | hr
      · exact hL.ro H h Rt ⟨r, hr, hq⟩ ⟨t, ht, hq'⟩
      · obtain rfl := List.mem_singleton.mp hr
        exact (Rt.free q ⟨t, ht, hq'⟩).2.2.2 (inRange_one hq)
  have roReg : ∀ {ts : List (BitVec 64 × Nat)}, RoAt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 ts → ∀ t ∈ ts, OffStack m (c.S - 2464) t.1 t.2 ∧ (∀ i < t.2, ¬ σ'.own (off t.1 i)) ∧ GotApart t.1 t.2 := fun Rt t ht ↦
    ⟨Rt.offStack H h hf hSr ht, fun i hi ↦ (Rt.now H h ⟨t, ht, inRange_lt' hi⟩).2.2.1, (Rt.off t ht).2⟩
  have mtl : (addrOf inTaskTlsIndexLabel, 16) ∈ prodRo := List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have mrc : (TranscriptTier.rcAddr, TranscriptTier.rcSize) ∈ prodRo := List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have mwk : (addrOf workerIdTlsIndexLabel, 16) ∈ jobRo := List.mem_append_left _ List.mem_cons_self
  have inTb : ∀ {t}, t ∈ tableRegions productsRodata → t ∈ prodRo := fun ht ↦ List.mem_append_right _ ht
  have scrT : ScratchPre c.T { c.sc with lines := lines } (lentRs c g.taken ++ prodRo) := hL.scratchPre H h h48 R
  have hpan := h.panicSafe H
  have hti := R.tlsIndexAt H h mtl hti0
  have etb : ({ c.sc with lines := lines } : Scratches).tbs 0 = c.tb := htb
  have psNow : PsPre σ' (reg m .rdx) g.ps m.dmem := by
    rw [hdx, hps]
    refine ⟨?_, hsent.1, fun i hi ↦ ((R.now H h ⟨_, mrc, inRange_lt' hi⟩).1).trans (hps0.2.2 i hi)⟩
    have := hsent.2
    rw [List.append_nil] at this
    exact this
  have sh := hL.sharedApart H h h48 hf hSr R
  have hsmall : g.D ≤ 56 := by
    rw [hD]
    exact depth_small (h.rtPre H hf hSr) (hlv 0).1 fun x hx ↦ h.own.live x (ho x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨0, List.mem_finRange 0, hx⟩)))
  refine ⟨⟨h.df, ?_, h.rtPre H hf hSr, h.ready, ?_, ?_, fun x hx ↦ h.own.live x (ho x (List.mem_append_right _ hx)), hD, psNow, ⟨(R.sub fun _ ↦ inTb).tablesAt H h hf hSr fun t ht ↦ htab0.1 t (List.mem_append_right _ ht), ?_⟩,
    (J.sub fun _ hr ↦ List.mem_append_right _ hr).vtablesAt H h fun v hv ↦ hvt0 v (mem_vts hv), ?_, ?_, ?_, ?_, fun _ hq ↦ h.scr_stack H hf hSr hq, ?_, hti.1, hti.2.2, by rw [etb]; exact h.inTask, J.tlsIndexAt H h mwk htw0, J.rodataSafe H h, ?_, ?_, ?_⟩, etb, hroot, hE.call.threads, by rw [hps]; exact hE.call.proof,
    fun q hq ↦ (J.now H h (inRegions_mono (fun _ hr ↦ List.mem_append_right _ hr) hq)).2.2.2.2.1, hruns, ⟨?_, ?_, fun r hr ↦ (R.off r (inTb hr)).2⟩, hsmall,
    fun q hq ↦ (inRegions_app.mp hq).elim (fun hq ↦ (R.now H h (inRegions_mono (fun _ ↦ inTb) hq)).2.2.2.2.1) fun hq ↦ (J.now H h (inRegions_mono (fun _ hr ↦ List.mem_append_left _ hr) hq)).2.2.2.2.1,
    fun q hq ↦ b.hole q hq (hE.call.hole q hq)⟩
  · rw [h.rsp, H.sub (by omega)]
    have := H.align
    have := H.rsp
    omega
  · rw [hdi]
    exact (b.seen_frame (n := c.S - 2464) hE (by omega) (o := 1392) (k := 96) (by decide) (by decide)).1.map
  · intro t
    rw [hsi]
    exact hlv t
  · rw [hrs]
    exact fun q hq hq' ↦ hL.ro H h R hq' (inRegions_mono (fun _ ↦ inTb) hq)
  · obtain ⟨p1, p2⟩ := hL.panicFree H h h48 hf hSr hto.count R
    rw [hrs]
    exact ⟨p1, fun q h1 h2 ↦ p2 q h1 (inRegions_mono (fun r hr ↦ (List.mem_append.mp hr).elim (fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)) fun hr ↦ List.mem_append_right _ hr) h2)⟩
  · have hs := R.rodataSafe H h
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact hs r (inTb hr)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hpan _ (List.mem_singleton_self _)
        · obtain rfl := List.mem_singleton.mp hr
          exact hs _ mrc
    · obtain rfl := List.mem_singleton.mp hr
      exact hs _ mtl
  · rw [hrs, etb]
    have ap := roAp R prodRo_pos
    refine ⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨regT.2, List.pairwise_singleton _ _, fun r hr t ht ↦ ?_⟩, List.pairwise_singleton _ _, fun r hr t ht ↦ ?_⟩⟩
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact regT.1 r hr
        · obtain rfl := List.mem_singleton.mp hr
          exact roReg R _ mtl
      · obtain rfl := List.mem_singleton.mp hr
        exact roReg R _ mrc
    · obtain rfl := List.mem_singleton.mp ht
      exact ap r hr _ mtl
    · obtain rfl := List.mem_singleton.mp ht
      rcases List.mem_append.mp hr with hr | hr
      · exact ap r hr _ mrc
      · obtain rfl := List.mem_singleton.mp hr
        exact hE.call.rcOff
  · rw [hrs, etb]
    intro q hq ⟨r, hr, hin⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact scrT q hq ⟨r, List.mem_append_left _ hr, hin⟩
        · obtain rfl := List.mem_singleton.mp hr
          exact t4 ((show q = c.tb + addrOf inTaskDtpoffLabel from inRange_one hin) ▸ hq)
      · obtain rfl := List.mem_singleton.mp hr
        exact scrT q hq ⟨_, List.mem_append_right _ mtl, hin⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact scrT q hq ⟨_, List.mem_append_right _ mrc, hin⟩
  · rw [hrs, etb]
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sh
    have cs : ∀ {r}, r ∈ lentRs c g.taken ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ tableRegions productsRodata → r = (c.tb + addrOf inTaskDtpoffLabel, 1) ∨ r ∈ lentRs c g.taken ++ prodRo := fun {r} hr ↦ by
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · exact (List.mem_append.mp hr).elim (fun hr ↦ .inr (List.mem_append_left _ hr)) fun hr ↦ .inl (List.mem_singleton.mp hr)
          · obtain rfl := List.mem_singleton.mp hr
            exact .inr (List.mem_append_right _ mtl)
        · obtain rfl := List.mem_singleton.mp hr
          exact .inr (List.mem_append_right _ mrc)
      · exact .inr (List.mem_append_right _ (inTb hr))
    refine ⟨s1, s2, s3, fun q hq ↦ ?_, fun hT q hq ↦ ?_, s6⟩
    · obtain ⟨b1, b2, b3, b4⟩ := s4 q hq
      refine ⟨b1, b2, b3, fun ⟨r, hr, hin⟩ ↦ ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact b4 ⟨r, List.mem_append_left _ hr, hin⟩
      · rcases cs hr with rfl | hr
        · exact t5 ((show q = c.tb + addrOf inTaskDtpoffLabel from inRange_one hin) ▸ hq)
        · exact b4 ⟨r, List.mem_append_right _ hr, hin⟩
    · obtain ⟨b1, b2, b3, b4, b5⟩ := s5 hT q hq
      refine ⟨b1, b2, b3, b4, fun r hr hin ↦ ?_⟩
      rcases cs hr with rfl | hr
      · exact absurd ((show q = c.tb + addrOf inTaskDtpoffLabel from inRange_one hin) ▸ hq) (hto.ro hT)
      · exact b5 r hr hin
  · rw [hrs, etb]
    exact ⟨regT, roReg J, fun t ht r hr ↦ (roAp J jobRo_pos r hr t ht).symm⟩
  · exact fun q hq hq' ↦ (J.now H h hq').2.2.2.1 hq
  · exact fun q hq hq' ↦ (J.now H h hq').2.2.2.2.1 (.inr hq)
  · intro q hq ⟨r, hr, hin⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact (R.now H h ⟨r, inTb hr, hin⟩).2.2.2.1 hq
    · obtain rfl := List.mem_singleton.mp hr
      exact (J.now H h ⟨_, mwk, hin⟩).2.2.2.1 hq
  · exact fun ⟨r, hr, hin⟩ ↦ (R.free _ ⟨r, inTb hr, hin⟩).2.2.2 rfl

end

#guard_axioms products_call

end

end ProverAsm.Bus.X64.Balance.Trees
