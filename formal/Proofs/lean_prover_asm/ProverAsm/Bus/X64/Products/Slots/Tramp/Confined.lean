module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.Job
public import ProverAsm.Bus.X64.Products.Slots.Confined
public import ProverAsm.Runtime.X64.Restrict
import ProverAsm.Heavy

/-!
# A slot trampoline's claims, confined

`slot_runIn`: the trampoline of `slot_jobSpec` meets `SlotRunIn`. The claim's two segments, to the call of `__tls_get_addr` (`entry_call`) and from its return
(`claim_run`), each run on the memory that holds the claim's own bytes alone (`confine`).
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverAsm.Runtime
open ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open LeanVM.Parameters

public section

/-- The return address depends on RSP and the 8 bytes there. -/
private theorem retOf_of {x y : MachineData} (hr : rspOf x = rspOf y)
    (hd : ∀ i < 8, x.dmem.get? (rspOf y + BitVec.ofNat 64 i) = y.dmem.get? (rspOf y + BitVec.ofNat 64 i)) : retOf x = retOf y := by
  unfold retOf
  rw [hr, loadInt_on hd]

variable [Host] {tc : TrampCode} {k S S' tasks : Nat} {y : SlotView} {cell : BitVec 64} {P : DataMem → Prop} {inputs W O : BitVec 64 → Prop} {c : Claim}
  {m : MachineData}

/-- **`__tls_get_addr`'s stack is the trampoline's**, below the frame. -/
theorem AtTls.stack (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W O c m) {st : MachineState} (h : AtTls tc k y m st) :
    StackOk st.data S' ∧ (∀ p, scratchRet st.data S' p → scratchRet m S p) ∧
      (∀ p, scratch st.data S' p → scratch m S p ∧ p.toNat < (rspOf m).toNat - fr (3 * tc.m3)) ∧ CallRule st.data := by
  have hS := hx.hS
  have hr1 := hx.rsp_ge
  have hr2 := hx.rsp_lt
  have hfrS := hx.fr_le
  have hfb := hx.fb_toNat
  have hstk : StackOk st.data S' := by
    refine ⟨by rw [h.rsp, hfb]; omega, by rw [h.rsp, hfb]; omega, fun i hi ↦ h.kept _ ?_⟩
    have := hx.st.2.2 (S - fr (3 * tc.m3) - S' + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fr (3 * tc.m3) - S' + i) =
      rspOf st.data - BitVec.ofNat 64 S' + BitVec.ofNat 64 i by
        rw [h.rsp]; unfold fb stackBelow; bv_omega] at this
  refine ⟨hstk, fun p hp ↦ ?_, fun p hp ↦ ?_, by rw [h.rsp, hfb]; have := hx.al; unfold fr at hfrS ⊢; omega, h.df⟩
  · rw [scratchRet_iff hstk, h.rsp, hfb] at hp
    rw [scratchRet_iff hx.st]
    omega
  · rw [scratch_iff hstk, h.rsp, hfb] at hp
    rw [scratch_iff hx.st]
    omega

/-- **The state in which `__tls_get_addr` returns**, from that at its call, when the call kept the claim's bytes but its own stack. -/
theorem AtTls.back (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W O c m) {st1 st2 : MachineState} {tb : BitVec 64} (h : AtTls tc k y m st1)
    (hpc : st2.pc = retOf st1.data) (hrsp : rspOf st2.data = rspOf st1.data + 8#64) (hregs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r)
    (hdf : st2.data.df = false) (hrax : reg st2.data .rax = tb)
    (hmem : ∀ q, (m.dmem.get? q).isSome → ¬ scratch st1.data S' q → st2.data.dmem.get? q = st1.data.dmem.get? q)
    (hkept : ∀ q, (m.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome) : AtB1 tc k S y tb O m st2 := by
  have hS := hx.hS
  have hr1 := hx.rsp_ge
  have hr2 := hx.rsp_lt
  have hfrS := hx.fr_le
  have hfr48 : 64 ≤ fr (3 * tc.m3) := by unfold fr; omega
  have hfb := hx.fb_toNat
  obtain ⟨-, -, hlow, -⟩ := h.stack hx
  have hfr : ∀ o < fr (3 * tc.m3) + 8, st2.data.dmem.get? (fb (3 * tc.m3) m + BitVec.ofNat 64 o) = st1.data.dmem.get? (fb (3 * tc.m3) m + BitVec.ofNat 64 o) :=
    fun o ho ↦ hmem _ (hx.frame_mapped o ho) fun hs ↦ by
      have := (hlow _ hs).2
      rw [hx.fb_add_toNat ho] at this
      omega
  have hword : ∀ o v, o + 8 ≤ fr (3 * tc.m3) + 8 → WordAt st1.data.dmem (fb (3 * tc.m3) m + BitVec.ofNat 64 o) 8 v →
      WordAt st2.data.dmem (fb (3 * tc.m3) m + BitVec.ofNat 64 o) 8 v := fun o v h2 hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr (o + i) (by omega)
  refine ⟨hpc.trans h.ret, by rw [hrsp, h.rsp], (hregs .rbx rfl).trans h.rbx, (hregs .r15 rfl).trans h.r15, (hregs .r14 rfl).trans h.r14,
    (hregs .r12 rfl).trans h.r12, hrax, ⟨fun p hs _ hp ↦ ?_, fun q _ hq ↦ hkept q hq, ?_, fun j hj ↦ ?_⟩, hdf⟩
  · rw [hmem p hp fun h' ↦ hs (hlow p h').1, h.so p fun h' ↦ hs ?_]
    rw [Sym.inRange_iff (by have := hx.frame_noWrap; omega), hfb] at h'
    rw [scratch_iff hx.st]
    omega
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.saves
    exact ⟨hword _ _ (by omega) s1, hword _ _ (by omega) s2, hword _ _ (by omega) s3, hword _ _ (by omega) s4, hword _ _ (by omega) s5,
      hword _ _ (by omega) s6⟩
  · have e : rspOf m + BitVec.ofNat 64 j = fb (3 * tc.m3) m + BitVec.ofNat 64 (fr (3 * tc.m3) + j) := by
      unfold fb stackBelow; bv_omega
    rw [e, hfr _ (by omega), h.so _ fun h' ↦ by
      rw [Sym.inRange_iff (by have := hx.frame_noWrap; omega), hx.fb_add_toNat (by omega)] at h'
      omega]

/-- **A slot trampoline's claims, confined**: `tc` placed at `k` and the job's trampoline; the closure's contract on the tasks under every bound on the writes,
with `S'` bytes of stack, `S' + fr n ≤ S`, which the runtime's functions need too. -/
theorem slot_runInAt (hp : Placed tc.code k) {i : Fin 6} (hentry : trampoline i = tc.entry) {rt : Runtime} (hb : rt.budget ≤ S')
    (hS : S' + fr (3 * tc.m3) ≤ S) (hstride : y.stride = tc.stride) (hk : 3 * y.k = 4 * (3 * tc.m3)) {vt : BitVec 64}
    {val : Nat → List E} {out : Nat → DataMem → DataMem} {outs : Nat → List (BitVec 64 × Nat)} {Q : Nat → DataMem → Prop}
    (hcl : ∀ Wr, SlotTaskSpec (.claim rt Wr) (fun _ ↦ False) rt.loose S' tc.cl y tasks P inputs val outs Q) (hok : OutsOk y tasks W val out outs Q) :
    SlotRunInAt rt S cell i y vt tasks P inputs val out outs W := by
  rintro tbs stop e hgood hgo c hc m ks ⟨hrdi, hrsi, hrdx, hst, hal, hJ, -, -, -, hdf⟩ hgs hnum hJm _ hme hI _
  obtain ⟨⟨hws, -, hsnw, hst8, htls, htlsS, hdnw, hvnw⟩, hro, hreads, hR, hWs⟩ := hgood
  have N := hnum trivial
  have hcW : ∀ i, c.start ≤ i → i < c.stop → ∀ p, InRegions (outs i) p → W p := fun i _ h p hp ↦ hok.inW i (lt_of_lt_of_le h hc.2.1) p hp
  let Wo : BitVec 64 → Prop := fun q ↦ ∃ i, c.start ≤ i ∧ i < c.stop ∧ InRegions (outs i) q
  have hWoW : ∀ q, Wo q → W q := fun q ⟨i, h1, h2, h3⟩ ↦ hcW i h1 h2 q h3
  have hown : ∀ q, y.SlotB c.worker q → y.Slots q := fun q h ↦ SlotView.slotB_in hst8 hc.2.2 h
  set K := y.keep val e with hKdef
  set Ws := K.Wr (slotOutW y outs) m c with hWsdef
  have hslW : ∀ q, y.SlotB c.worker q → Ws q := fun q h ↦ .inl (.inl h)
  have hWoWs : ∀ q, Wo q → Ws q := fun q h ↦ .inl (.inr h)
  set R := RdNum True (tbs c.worker) (y.Rd inputs) with hRdef
  let A := AllocRd S R Ws m []
  let B := AllocWr S Ws m []
  have hRA : ∀ q, y.Rd inputs q → A q := fun q h ↦ .inl (.inl h)
  have hNA : ∀ q, Num (tbs c.worker) q → A q := fun q h ↦ .inl (.inr ⟨trivial, h⟩)
  have hSA : ∀ q, scratchRet m S q → A q := fun q h ↦ .inr (.inr (.inl h))
  have hWA : ∀ q, Ws q → A q := fun q h ↦ .inr (.inl h)
  have hretA : ∀ i < 8, A (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ hSA _ (by
    rw [scratchRet_iff hst, Sym.toNat_add_ofNat _ _ (by have := hst.2.1; omega)]; omega)
  obtain ⟨g, hg, hgd⟩ := exists_restrict A m.dmem
  let mr : MachineData := { m with dmem := g }
  have hretr : retOf mr = retOf m := retOf_of rfl fun i hi ↦ hg _ (hretA i hi)
  have hge : ∀ q, y.Rd inputs q → g.get? q = e.get? q := fun q hq ↦ (hg q (hRA q hq)).trans (hme q ⟨.inl hq, fun h ↦ (hR q hq).1 (hown q h)⟩)
  have hmap : ∀ {a : BitVec 64} {n : Nat}, n ≤ 2 ^ 64 → (∀ q, InRange a n q → A q ∧ (m.dmem.get? q).isSome) → Mapped g a n := fun hn h i hi ↦ by
    obtain ⟨h1, h2⟩ := h _ (inRange_add_lt hi (by omega))
    rw [hg _ h1]; exact h2
  have hword : ∀ {a : BitVec 64} {v : Nat}, (∀ i < 8, y.Rd inputs (a + BitVec.ofNat 64 i)) → WordAt e a 8 v → WordAt g a 8 v := fun h hw ↦
    hw.of_agree fun i hi ↦ hge _ (h i hi)
  have htR : ∀ i < 16, y.Rd inputs (addrOf tlsIndex + BitVec.ofNat 64 i) := fun i hi ↦ .inr (.inl (inRange_self_add hi (by decide)))
  have hstr : 0 < y.T := Nat.zero_lt_of_lt hc.2.2
  have hk64 : 8 + 24 * y.k < 2 ^ 64 := by have := Nat.le_mul_of_pos_right y.stride hstr; omega
  have hgot : ∀ l ∈ ["memcpy", "memset"], ∀ q, InRange (gotAddr l) 8 q → A q := fun l hl q hq ↦ .inr (.inr (.inr (.inl ⟨l,
    (show ["memcpy", "memset"].Sublist runtimeSyms by decide).subset hl, fun h ↦ absurd (h ▸ hl) (by decide), hq⟩)))
  let cell' := tbs c.worker + addrOf dtpoff
  have hx : Ctx (3 * tc.m3) S S' y cell' tasks P inputs Wo (fun _ ↦ False) c mr :=
    { hS, hk, hn := by have := tc.m3_pos; omega
      st := ⟨hst.1, hst.2.1, hmap (by have := hst.1; have := hst.2.1; omega) fun q hq ↦ ⟨hSA q hq, ProverX64V3Clmul.Runtime.Mapped.get_of_inRange hst.2.2 hq⟩⟩
      al := hal
      inv := ⟨fun w hw ↦ ⟨hword (fun i hi ↦ .inl ⟨w, hw, inRange_self_add hi (by decide)⟩) (hws w hw).1, (hws w hw).2⟩,
        hmap hk64.le fun q hq ↦ ⟨hWA q (hslW q hq), hJm q (.inl (hown q hq))⟩, hsnw, hst8,
        ⟨hmap (by decide) fun q hq ↦ ⟨hRA q (.inr (.inl hq)), hJm q (.inr (.inl (.inr (.inl hq))))⟩, htls.2.1, hword (fun i hi ↦ by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact htR (8 + i) (by omega)) htls.2.2⟩, htlsS, hdnw, hvnw⟩
      ro := fun t ht ↦ by
        obtain ⟨h1, h2, h3⟩ := hro t ht
        refine ⟨fun i hi ↦ ?_, h2, h3⟩
        rw [hge _ (.inr (.inr (.inl ⟨_, List.mem_map_of_mem ht, inRange_add_lt hi (by unfold NoWrap at h2; omega)⟩)))]
        exact h1 i hi
      reads := fun d hd ↦ hreads d fun p hp ↦ (hd p hp).trans (hge p (.inr (.inr (.inr hp))))
      ap := fun p hp ↦ by
        obtain ⟨h1, h2⟩ := hR p (.inr (.inr hp.symm))
        exact ⟨h1, fun h ↦ h2 (hWoW p h)⟩
      wsl := fun p hp ↦ hWs p (hWoW p hp)
      mp := fun p hp ↦ by
        rcases hp with hp | hp
        · rw [hg p (hRA p (.inr (.inr (.inr hp))))]; exact hJm p (.inr (.inl (.inr (.inr (.inr hp)))))
        · rw [hg p (hWA p (hWoWs p hp))]; exact hJm p (.inr (.inr (hWoW p hp)))
      claim := hc
      cw := N.word.of_agree fun i hi ↦ hg _ (hNA _ (inRange_self_add hi (by decide)))
      cellNW := N.noWrap
      J := fun p hp h ↦ by
        rcases h with (h | h | h | h) | h | h | h
        · exact hJ p hp (.inl (hown p h))
        · exact hJ p hp (.inr (.inl (.inl h)))
        · exact hJ p hp (.inr (.inl (.inr (.inl h))))
        · exact N.stack p h hp
        · exact hJ p hp (.inr (.inl (.inr (.inr (.inl h)))))
        · exact hJ p hp (.inr (.inl (.inr (.inr (.inr h)))))
        · exact hJ p hp (.inr (.inr (hWoW p h)))
      offRt := fun _ _ h ↦ h
      offGot := fun p hp ↦ hp.elim (fun h ↦ hgo.2 p (h.imp_right fun h ↦ .inr (hWoW p h))) (hgs.2 p)
      rdi := hrdi, rsi := hrsi, rdx := hrdx, df := hdf }
  have hgi : GotIn (fun _ ↦ False) g := ⟨fun l hl ↦ by
    obtain ⟨h1, h2⟩ := hgs.1 l ((show ["memcpy", "memset"].Sublist runtimeSyms by decide).subset hl)
    exact ⟨h1.of_agree fun i hi ↦ hg _ (hgot l hl _ (inRange_self_add hi (by decide))), h2, fun _ _ h ↦ h⟩, hgo.1.sublist (by decide)⟩
  have : FrW (.claim rt B) S y c mr := ⟨fun p h ↦ .inr (.inl h), fun p h ↦ .inl (hslW p h)⟩
  have : OutW (.claim rt B) outs c := ⟨fun i h1 h2 p h ↦ .inl (hWoWs p ⟨i, h1, h2, h⟩)⟩
  have : OutIn Wo outs c := ⟨fun i h1 h2 p h ↦ ⟨i, h1, h2, h⟩⟩
  have hent : Kraken.label! (trampoline i) = Host.addrOf (k + tc.o 0) := by rw [hentry]; exact hp.label tc.entry_at
  show Eventually _ _ (⟨m, Kraken.label! (trampoline i)⟩ : MachineState)
  rw [hent]
  refine (confine (Rd := A) (Wr := B) (g := g) hg hgd (entry_call (C := .claim rt B) hp hx)).monoR fun st1 ⟨g1, h1, hr1, hso1, hk1⟩ ↦ .inr ⟨⟨hso1, hk1⟩, ?_⟩
  obtain ⟨hstk1, hsub1, hlow1, hcr1⟩ := h1.stack hx
  have hretS : ∀ i < 8, scratchRet st1.data S' (rspOf st1.data + BitVec.ofNat 64 i) := fun i hi ↦ by
    have h3 : S' ≤ (rspOf st1.data).toNat := hstk1.1
    have h4 : (rspOf st1.data).toNat + 8 ≤ 2 ^ 64 := hstk1.2.1
    refine (scratchRet_iff (m := { st1.data with dmem := g1 }) hstk1).mpr ?_
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    exact ⟨by show (rspOf st1.data).toNat - S' ≤ _; omega, by show _ < (rspOf st1.data).toNat + 8; omega⟩
  have hretE : retOf st1.data = retOf { st1.data with dmem := g1 } := retOf_of rfl fun i hi ↦ hr1 _ (hSA _ (hsub1 _ (hretS i hi)))
  have hret1 : retOf st1.data = Host.addrOf (k + tc.o 1) := hretE.trans h1.ret
  have hrdi1 : reg st1.data .rdi = addrOf tlsIndex := h1.rdi
  have hstkR : StackOk st1.data S' := ⟨hstk1.1, hstk1.2.1, fun i hi ↦
    (congrArg Option.isSome (hr1 (rspOf st1.data - BitVec.ofNat 64 S' + BitVec.ofNat 64 i) (hSA _ (hsub1 _ (inRange_add_lt hi (by
      have h3 : S' ≤ (rspOf st1.data).toNat := hstk1.1
      have h4 : (rspOf st1.data).toNat + 8 ≤ 2 ^ 64 := hstk1.2.1
      omega)))))).trans (hstk1.2.2 i hi)⟩
  refine .tls (S' := S') ⟨hb, hstkR, hsub1, hcr1⟩ h1.pc (by rw [hrdi1]; exact fun q hq ↦ .inl (.inr (.inl hq))) (by rw [hrdi1]; exact htls.2.1) fun st2 hcb hrax ↦ ?_
  refine ⟨⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩, ?_⟩
  obtain ⟨g2, hg2, hgd2⟩ := exists_restrict A st2.data.dmem
  have htw : wordOf st1.data.dmem (reg st1.data .rdi + 8#64) 8 = 0 := by
    have h0 : WordAt g1 (addrOf tlsIndex + 8#64) 8 0 := hx.inv.2.2.2.2.1.2.2.of_agree fun i hi ↦ h1.so _ fun h ↦ hx.frame_notJS (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) (.inl (.inr (.inr (.inl (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_self_add (i := 8 + i) (by omega) (by decide))))))
    rw [hrdi1]
    exact (h0.of_agree fun i hi ↦ hr1 _ (hRA _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact htR (8 + i) (by omega)))).2
  have h2 : AtB1 tc k S y (tbs c.worker) (fun _ ↦ False) mr ⟨{ st2.data with dmem := g2 }, st2.pc⟩ := by
    refine h1.back hx (hcb.pc.trans (hret1.trans h1.ret.symm)) hcb.rsp hcb.regs hcb.df (hrax.trans (by rw [htw]; exact BitVec.add_zero _)) (fun q hq hs ↦ ?_) fun q hq ↦ ?_
    · have hA := hgd q hq
      exact (hg2 q hA).trans ((hcb.mem q hA hs id).trans (hr1 q hA))
    · have hA := hgd q hq
      show (g2.get? q).isSome
      rw [hg2 q hA]
      refine hcb.mapped q hA ?_
      rw [hr1 q hA]
      exact h1.kept q hq
  refine (confine (Rd := A) (Wr := B) (g := g2) hg2 hgd2 (claim_run (C := .claim rt B) (rt := rt.loose) (S' := S') hp rfl hstride (hcl B) hok hx hgi h2
    fun _ _ hf ↦ absurd hf (Runtime.loose_fixes g2))).monoR fun st3 ⟨g3, h3, hr3, hso3, hk3⟩ ↦ .inr ⟨⟨hso3, hk3⟩, ?_⟩
  rcases h3 with h3 | h3
  swap
  · exact h3.elim
  have hsl := hx.slot_lt
  have hlen : 8 + 24 * y.k = 8 + 32 * (3 * tc.m3) := hx.slotB_len
  have hlowJ : ∀ q, JS y c.worker cell' inputs Wo q → ¬ Low mr S q := fun q h ↦ hx.JS_notLow h
  refine ⟨h3.pc.trans hretr, h3.rsp, h3.sv, h3.df, ⟨⟨rfl, fun q hq ↦ ?_⟩, fun _ h ↦ (nomatch h), fun ks' hI' q hq ↦ ?_⟩, fun _ h ↦ (nomatch h)⟩
  · have hWq : Wo q := hq
    rw [hr3 q (hWA q (hWoWs q hWq))]
    refine (h3.rest q (fun h ↦ hWs q (hWoW q hWq) (hown q h)) (hlowJ q (.inr (.inr (.inr hWq))))).trans ?_
    rw [eT_stop]
    exact loopEff_in hok.loc c g2 e hq
  · have hpi : q = y.slot c.worker + BitVec.ofNat 64 (q - y.slot c.worker).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have hlt : (q - y.slot c.worker).toNat < 8 + 32 * (3 * tc.m3) := by
      have := hq; unfold SlotView.SlotB InRange at this; omega
    have hvals : y.vals (ks'.foldl (fun d c ↦ y.slotEff val c d) e) (y.slot c.worker) = y.vals g2 (y.slot c.worker) :=
      SlotView.vals_congr fun p hp' ↦ by
        rw [← hI' p hp', ← hg p (hWA p (hslW p hp'))]
        exact (hx.JS_dT h2.mem (.inl (.inl hp'))).symm
    rw [hr3 q (hWA q (hslW q hq)), List.foldl_append, List.foldl_cons, List.foldl_nil, SlotView.get?_slotEff hk64, slotBytes_eq hvals, length_outBytes,
      length_accAt hok.len _ (SlotView.length_vals _ _), ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hpi]
    rw [h3.slot _ hlt, ← hpi]

/-- **`slot_runInAt` for each cause of a refused request.** -/
theorem slot_runIn (hp : Placed tc.code k) {i : Fin 6} (hentry : trampoline i = tc.entry) {rt : Runtime} (hb : rt.budget ≤ S')
    (hS : S' + fr (3 * tc.m3) ≤ S) (hstride : y.stride = tc.stride) (hk : 3 * y.k = 4 * (3 * tc.m3)) {vt : BitVec 64}
    {val : Nat → List E} {out : Nat → DataMem → DataMem} {outs : Nat → List (BitVec 64 × Nat)} {Q : Nat → DataMem → Prop}
    (hcl : ∀ Wr, SlotTaskSpec (.claim rt Wr) (fun _ ↦ False) rt.loose S' tc.cl y tasks P inputs val outs Q) (hok : OutsOk y tasks W val out outs Q) :
    SlotRunIn rt S cell i y vt tasks P inputs val out outs W := fun short ↦ by
  have t := @slot_runInAt (Host.because short)
  exact t hp hentry hb hS hstride hk hcl hok

#guard_axioms slot_runIn

end

end ProverAsm.Bus.X64.Products.Tramp
