module

public import ProverAsm.Bus.X64.LeaveGroups.Frees

/-!
# `leave_groups`' frees: the steps

A leaf of a free's cut writes the frame and the state's words not yet stored (`Inp.pf_write`) and stores its
words (`stored_words`); a block of capacity `0` is not freed (`pf_skip`); `free` of a block from `fb` takes it
from the runtime (`Inp.pf_free`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

public section

/-- The code's word `u` is the state's word `u` as the frees store it. -/
theorem sv_eval [Kraken.Labels] {E : Env} {n : Nat} (hn : 64 * n < 2 ^ 64) (h29 : E.vars 29 = BitVec.ofNat 64 (64 * n))
    {u : Nat} (hu : u < 9) : ((wS u).eval E).toNat = wv n (E.vars 26) u := by
  have h29' : (E.vars 29).toNat = 64 * n := by rw [h29, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  interval_cases u <;> first | exact h29' | rfl

/-- **The state's words a leaf stored.** -/
theorem stored_words [Kraken.Labels] {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d)
    {a : BitVec 64} (hb1 : E.regions[1]? = some (a, 104)) {n : Nat} (hn : 64 * n < 2 ^ 64)
    (h29 : E.vars 29 = BitVec.ofNat 64 (64 * n)) {i j : Nat} (hj : j ≤ 9) (hst : stored Sy i j = true) :
    ∀ u, i ≤ u → u < j → UsizeAt d.dmem (off a (8 * u)) (wv n (E.vars 26) u) := fun u hiu huj ↦ by
  have hw := List.all_eq_true.mp hst u (List.mem_range'_1.mpr ⟨hiu, by omega⟩)
  rw [← sv_eval hn h29 (by omega)]
  exact usizeAt_of_bytes fun t ht ↦ by
    have := bytes_at hm hb1 (off := 8 * u) (w := 8) (by omega) (wrote_spec hw) t ht
    rwa [off]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- A byte of the state's: data memory at the entry, not the runtime's, in no block, no GOT slot's. -/
theorem Inp.state_facts {i : Nat} (hi : i < 104) :
    (m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (reg m0 .rdi + BitVec.ofNat 64 i) ∧
      ¬InRegions b.blocks (reg m0 .rdi + BitVec.ofNat 64 i) ∧
      ∀ l ∈ runtimeSyms, ∀ t < 8, reg m0 .rdi + BitVec.ofNat 64 i ≠ gotAddr l + BitVec.ofNat 64 t :=
  ⟨I.mapped i hi, (I.reg_facts (state_mem m0 ly b) hi).1, I.not_blocks (state_mem m0 ly b) I.state_not_block hi,
    (I.reg_facts (state_mem m0 ly b) hi).2.2⟩

omit [Host] I in
/-- A byte of data memory at the entry, not the runtime's then, in no block, is not the runtime's at a free's
cut. -/
theorem own_miss {σ : RtState} (hown : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ InRegions b.blocks a) {a : BitVec 64}
    (hm : (m0.dmem.get? a).isSome) (hn : ¬σ0.own a) (hb : ¬InRegions b.blocks a) : ¬σ.own a := fun ho ↦ by
  rcases hown a ho with h | h | h
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact hb h

/-- **A free's cut across a leaf's writes** to the stack and the state's words from `lo`. -/
theorem Inp.pf_write (hS : 256 ≤ S) {s w lo hi : Nat} {d d' : MachineData} (h : PF rt σ0 m0 ly b s w g d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hh : HoleKept d d') (hdf : d'.df = d.df)
    (hR : ∀ a, R a → FrB m0 a ∨ ∃ i, lo ≤ i ∧ i < hi ∧ a = reg m0 .rdi + BitVec.ofNat 64 i)
    (hlo : 8 * w ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ 104) : PF rt σ0 m0 ly b s w g d' := by
  obtain ⟨hd, hK, hg26, ⟨σ, hrt, hown, hl1, hl2, hl3, hB⟩, hrows, hws⟩ := h
  have hRb : ∀ a, R a → (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬InRegions b.blocks a ∧
      ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t := fun a ha ↦ by
    rcases hR a ha with h | ⟨i, -, hi', rfl⟩
    · exact I.stack_facts (I.frame_scratch hS h).2
    · exact I.state_facts (by omega)
  have hnw := (I.region (state_mem m0 ly b)).1.1
  unfold NoWrap at hnw
  simp only at hnw
  refine ⟨hdf.trans hd, hK, hg26, ⟨σ, ⟨⟨rt.inv_frame σ _ _ hrt.1.1 fun a ha ↦ hs a fun hr ↦
      own_miss hown (hRb a hr).1 (hRb a hr).2.1 (hRb a hr).2.2.1 ha,
    LibcWitness.LiveApart.kept hrt.1.2.1 hk,
    LibcWitness.GotSlots.frame hrt.1.2.2 fun l hl i hi ↦ hs _ fun hr ↦ (hRb _ hr).2.2.2 l hl i hi rfl⟩,
      hrt.2.1.trans hh, hrt.2.2⟩,
    hown, hl1, hl2, hl3, hB.kept hk⟩, fun i hi t ht ↦ ?_, fun u hu ↦ ?_⟩
  · have h := hrows i hi t ht
    rw [E_toBytes_length] at ht
    rw [addr_add] at h ⊢
    rw [← h]
    exact hs _ fun hr ↦ old_new hB (show 24 * i + t < 1536 * nG ly by omega) (hRb _ hr).1 (hRb _ hr).2.1 rfl
  · refine UsizeAt.of_eq (hws u hu) fun t ht ↦ hs _ fun hr ↦ ?_
    rw [off, addr_add] at hr
    rcases hR _ hr with h | ⟨i, hlo', hi', he⟩
    · exact I.not_stack (state_mem m0 ly b) (show 8 * u + t < 104 by omega) (I.frame_scratch hS h).2
    · have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega

omit I in
/-- A block of capacity `0` is not freed. -/
theorem pf_skip {s w : Nat} {d : MachineData} (h : PF rt σ0 m0 ly b s w g d) : PF rt σ0 m0 ly b (s + 1) w g d := by
  obtain ⟨hd, hK, hg26, ⟨σ, hrt, hown, hl1, hl2, hl3, hB⟩, hrows, hws⟩ := h
  refine ⟨hd, hK, hg26, ⟨σ, hrt, hown, hl1, hl2, fun x hx ↦ hl3 x ?_, hB⟩, hrows, hws⟩
  rw [List.mem_filter] at hx ⊢
  have e : List.drop (s + 1) (fb b) = List.drop 1 (List.drop s (fb b)) := by rw [List.drop_drop]
  rw [e] at hx
  exact ⟨List.drop_subset _ _ hx.1, hx.2⟩

/-- A byte of a free's leaf's ranges: the stack's, or a state's byte from `lo`. -/
theorem Inp.lim_F (hS : 256 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtF k S σ0 m0 b A P g st) (hstd : StdL A = true) {d' : MachineData} {lo hi : Nat} (hhi : hi ≤ 104)
    {L : List (Nat × Nat × Nat)} (hL : ∀ q ∈ L, q = (0, 0, 256) ∨ q = (1, lo, hi)) {a : BitVec 64}
    (ha : InLim (A.envAt k g d') L a) :
    FrB m0 a ∨ ∃ i, lo ≤ i ∧ i < hi ∧ a = reg m0 .rdi + BitVec.ofNat 64 i := by
  rcases inLim_two hL ha with h | h
  · obtain ⟨hS0, hS1⟩ := I.stack
    have h256 := rsp_sub (x := rspOf m0) (n := 256) (by omega)
    have hb0 : (A.envAt k g d').regions[0]? = some (rspOf m0 - BitVec.ofNat 64 256, 264) := by
      rw [stdL_region_eq hA hstd (by decide)]; rfl
    exact .inl (inLim_single hb0 (by unfold NoWrap; rw [h256]; omega) h)
  · refine .inr ?_
    have hb1 : (A.envAt k g d').regions[1]? = some (reg m0 .rdi, 104) := by
      rw [stdL_region_eq hA hstd (by decide)]; rfl
    have hnw := (I.region (state_mem m0 ly b)).1.1
    unfold NoWrap at hnw
    simp only at hnw
    obtain ⟨q, hq, x, sz, hx, h1, h2⟩ := h
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb1, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    simp only at h1 h2
    obtain ⟨i, hi', rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := a) (n := 104) (by omega) (by omega)
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    exact ⟨i, by omega, by omega, rfl⟩

/-- **A free's leaf**: its writes to the frame and the state's words `lo` to `hi`, storing the words `w` to
`j`. -/
theorem Inp.pf_leaf (hS : 256 ≤ S) {A : Cut2} {s w : Nat}
    (hA : AtF k S σ0 m0 b A (PF rt σ0 m0 ly b s w) g st) (hstd : StdL A = true) {Sy : SState}
    {d' : MachineData} (hm : Match (A.envAt k g st.data) Sy d') {L : List (Nat × Nat × Nat)}
    (hwi : writesWithin Sy L = true) {lo hi : Nat} (hL : ∀ q ∈ L, q = (0, 0, 256) ∨ q = (1, lo, hi))
    (hlo : 8 * w ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ 104) {j : Nat} (hj : j ≤ 9) (hst : stored Sy w j = true) :
    PF rt σ0 m0 ly b s j g d' := by
  have hb1 : (A.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 104) := by
    rw [stdL_region_eq hA hstd (by decide)]; rfl
  obtain ⟨hd, hK, hg26, hσ, hrows, hws⟩ := I.pf_write hS hA.p (hm.sameOutside_within hA.wf hwi)
    (hm.kept_ro hA.wf) (holeKept_of_match hm hA.wf rfl) hm.df (fun a ha ↦ I.lim_F hS hA hstd hhi hL ha) hlo hlh hhi
  have hsz : 1536 * nG ly < 2 ^ 63 := I.size
  have hnew := stored_words hm hb1 (n := nG ly) (by omega) hK.2.2.2.2.2 hj hst
  exact ⟨hd, hK, hg26, hσ, hrows, fun u hu ↦ if hwu : u < w then hws u hwu else hnew u (by omega) hu⟩

/-- **A free's leaf to a cut**, storing the state's words `w` to `j`. -/
theorem Inp.f_next (hS : 256 ≤ S) {A B : Cut2} {s w : Nat}
    (hA : AtF k S σ0 m0 b A (PF rt σ0 m0 ly b s w) g st) (hstd : StdL A = true) {Sy : SState}
    {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {L : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A B 6 Sy L = true) {lo hi : Nat}
    (hL : ∀ q ∈ L, q = (0, 0, 256) ∨ q = (1, lo, hi)) (hlo : 8 * w ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ 104)
    (hcv : (A.dirty ++ L).all (covered [] [] A B) = true) (hBrs : B.rs.length = 6) (hal : B.aliases = [])
    (hbd : B.bounds = []) {j : Nat} (hj : j ≤ 9) (hst : stored Sy w j = true) :
    ∃ g', AtF k S σ0 m0 b B (PF rt σ0 m0 ly b s j) g' st' :=
  ⟨_, hA.next hm hpc hok (fresh2_none (by rw [hBrs])) (by rw [hal]; exact fun q hq ↦ by cases hq)
    (by rw [hbd]; exact fun q hq ↦ by cases hq)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcv h)) .inr)
    (I.pf_leaf hS hA hstd hm (edgeOk2_within hok) hL hlo hlh hhi hj hst)⟩

omit [Host] I in
/-- The state's blocks with positive sizes, from `fb`. -/
theorem blocks_split {s : Nat} {p : BitVec 64} {n : Nat} (hfb : (fb b)[s]? = some (p, n)) (hn : 0 < n) :
    b.blocks = ((fb b).take s).filter (fun x ↦ decide (0 < x.2)) ++
      (p, n) :: ((fb b).drop (s + 1)).filter (fun x ↦ decide (0 < x.2)) := by
  have hs : s < (fb b).length := by
    rcases Nat.lt_or_ge s (fb b).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hfb; cases hfb
  have hx : (fb b)[s] = (p, n) := by rw [List.getElem?_eq_getElem hs] at hfb; exact Option.some.inj hfb
  show (fb b).filter (fun x ↦ decide (0 < x.2)) = _
  conv_lhs => rw [← List.take_append_drop s (fb b), List.drop_eq_getElem_cons hs, hx]
  rw [List.filter_append, List.filter_cons_of_pos (by simpa using hn)]

/-- The state's blocks are distinct. -/
theorem Inp.blocks_nodup : b.blocks.Nodup := by
  have hsub : b.blocks.Sublist (preRegs m0 ly b) := by
    simp only [preRegs]
    exact ((List.sublist_append_right _ _).cons _).trans (List.sublist_append_right _ _)
  refine (I.pairwise.sublist hsub).imp_of_mem fun hx _ hap he ↦ ?_
  subst he
  have hpos : 0 < _ := (List.mem_filter.mp hx).2 |> of_decide_eq_true
  unfold Apart at hap
  omega

/-- **`free` of the block `s` of `fb`**, from a free's cut `A` whose leaf stores the state's words `w` to `j`, to
`B`. -/
theorem Inp.f_free (hfree : FreeSpec rt Sr) (hSr : Sr + 256 ≤ S) {A B : Cut2} {s w : Nat}
    (hA : AtF k S σ0 m0 b A (PF rt σ0 m0 ly b s w) g st) (hstd : StdL A = true) (hArs : A.rs.length = 6)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i)) {L : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B 6 Sy L [] [] = true) {lo hi : Nat}
    (hL : ∀ q ∈ L, q = (0, 0, 256) ∨ q = (1, lo, hi)) (hlo : 8 * w ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ 104)
    (hcv : (A.dirty ++ L ++ []).all (covered [] (exOf [] []) A B) = true) (hBrs : B.rs.length = 6)
    (hal : B.aliases = []) (hbd : B.bounds = []) {j : Nat} (hj : j ≤ 9)
    (hst : stored Sy w j = true) {p : BitVec 64} {n : Nat} (hfb : (fb b)[s]? = some (p, n)) (hn : 0 < n)
    (hrdi : reg st1.data .rdi = p) (hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 256) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF k S σ0 m0 b B (PF rt σ0 m0 ly b (s + 1) j) g' st2) st1 := by
  have hS : 256 ≤ S := by omega
  set E := A.envAt k g st.data with hE
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel (RelF σ0 b)) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hsz : 1536 * nG ly < 2 ^ 63 := I.size
  obtain ⟨hd, hK, hg26, ⟨σ, hrt, hown, hl1, hl2, hl3, hB⟩, hrows, hws'⟩ :=
    I.pf_leaf hS hA hstd hm (callOk2_within hok) hL hlo hlh hhi hj hst
  have hsplit := blocks_split hfb hn
  have hpn : (p, n) ∈ b.blocks := by rw [hsplit]; simp
  have hlive : (p, n) ∈ σ.live := hl3 _ (List.mem_filter.mpr ⟨List.mem_of_getElem?
    (by rw [List.getElem?_drop, Nat.add_zero]; exact hfb), by simpa using hn⟩)
  have hmap := hrt.1.2.1.2.2 (p, n) hlive
  have hpre : RtPre rt Sr σ st1.data := ⟨callee_stackOk_of I.rt.1.1 I.rt.1.2.1 hSr hrsp fun _ ha ↦ by
        obtain ⟨hm0, hn0, hb0, -⟩ := I.stack_facts ha
        exact hk0.getRt (fun h ↦ h.elim hn0 hb0) hm0, hrt.1.1, hrt.1.2.1, fun a ha ho ↦ by
      obtain ⟨hm0, hn0, hb0, -⟩ := I.stack_facts (rtPre_callee_stack I.rt hSr hrsp ha).1
      exact own_miss hown hm0 hn0 hb0 ho, hrt.1.2.2,
    fun l hl i hi hs ↦ I.rt.2.2.2.2.2 l hl i hi (rtPre_callee_stack I.rt hSr hrsp hs).1⟩
  have hPc : FreePre rt Sr σ n st1.data ∧ CallRule st1.data :=
    ⟨freePre_live hpre (by rw [show st1.data.regs.get64 .rdi = p from hrdi]; exact hlive) fun i hi hs ↦ by
      rw [show st1.data.regs.get64 .rdi = p from hrdi] at hs
      exact (I.blk_facts hpn hi).2.2 (rtPre_callee_stack I.rt hSr hrsp hs).1, I.call_rule hS hrsp hd⟩
  -- a byte of the caller's is not the call's
  have miss : ∀ {a : BitVec 64}, (m0.dmem.get? a).isSome → ¬σ0.own a → ¬InRegions b.blocks a →
      ((rspOf m0).toNat - 256 ≤ a.toNat ∨ ¬scratchRet m0 S a) →
      ¬(σ.own a ∨ scratch st1.data Sr a ∨ InRange p n a ∨ (st1.data.dmem.get? a).isNone) :=
    fun hm0 hn0 hb0 hs0 h ↦ by
      rcases h with h | h | h | h
      · exact own_miss hown hm0 hn0 hb0 h
      · exact I.scratch_miss hSr hrsp hs0 h
      · exact hb0 ⟨(p, n), hpn, h⟩
      · have := hk0.getRt (fun h ↦ h.elim hn0 hb0) hm0; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  -- the rows' block is not the call's
  have hBnw := hB.2.1
  unfold NoWrap at hBnw
  have bmiss : ∀ {i : Nat}, i < 1536 * nG ly →
      ¬(σ.own (g 26 + BitVec.ofNat 64 i) ∨ scratch st1.data Sr (g 26 + BitVec.ofNat 64 i) ∨
        InRange p n (g 26 + BitVec.ofNat 64 i) ∨ (st1.data.dmem.get? (g 26 + BitVec.ofNat 64 i)).isNone) :=
    fun hi h ↦ by
      rcases h with h | h | h | h
      · exact (hB.2.2 _ hi).2 h
      · obtain ⟨hm0, hn0, -⟩ := I.stack_facts (rtPre_callee_scratch I.rt hSr hrsp h).2.1
        exact old_new hB hi hm0 hn0 rfl
      · have hpnw := hmap.2.1
        rw [inRange_iff hpnw] at h
        obtain ⟨i', hi', he⟩ := addr_of_range h.1 h.2
        obtain ⟨hm0, hn0, -⟩ := I.blk_facts hpn hi'
        exact old_new hB hi hm0 hn0 he.symm
      · have := hB.1 _ hi; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  refine Eventually.mono (At2.call hA hm hpc (hfree σ n) hPc rfl
    (σ := []) (res := []) (resM := []) (p := 6) (lim := L) (clim := []) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data Sr a ∨ InRange p n a ∨ (st1.data.dmem.get? a).isNone)
    hok ?_) fun st2 h ↦ ⟨_, h⟩
  intro st2 ⟨⟨σ', hcase, hhk⟩, hdf2⟩
  obtain ⟨h0, -⟩ | ⟨-, hpost, hl⟩ := hcase
  · exact absurd (hrdi.symm.trans h0) hmap.2.2.1
  rw [hrdi] at hpost hl
  have hk2 := RtPostRel.keepFree hpost
  have hframe := hpost.2.2.2.1
  have hgC : gC [] [] [] E st2.data = g := funext fun _ ↦ rfl
  have hne : ∀ {x}, x ∈ ((fb b).drop (s + 1)).filter (fun x ↦ decide (0 < x.2)) → x ≠ (p, n) := fun hx he ↦ by
    have := I.blocks_nodup
    rw [hsplit, List.nodup_append, List.nodup_cons] at this
    exact this.2.1.1 (he ▸ hx)
  have hg26p : (g 26, 1536 * nG ly) ≠ (p, n) := fun he ↦ by
    obtain ⟨hm0, hn0, -⟩ := I.blk_facts hpn hn
    exact old_new hB (show 0 < 1536 * nG ly by have := hK.1; omega) hm0 hn0
      (by rw [Prod.mk.injEq] at he; rw [← he.1])
  have hl1' : (g 26, 1536 * nG ly) ∈ σ'.live := by rw [hl]; exact (List.mem_erase_of_ne hg26p).mpr hl1
  refine ⟨CallEff.of_rt_free hpost hk0 (fun a h ↦ (hown a h).elim (fun h ↦ .inl (.inl h))
      fun h ↦ h.elim .inr fun h ↦ .inl (.inr h)) (fun a h ↦ .inl (h.imp_left .inl))
      (fun a h ↦ .inl (.inl (.inr (rtPre_callee_scratch I.rt hSr hrsp h).1)))
      (fun a h ↦ .inl (.inr ⟨(p, n), hpn, h⟩))
      (fun r x n' hr i hi ↦ hk1 _ (hA.wf.mapped r x n' hr i hi)) (fun r x n' hr i hi h ↦ ?_),
    (fun c hc ↦ by cases hc), fresh2_none (by rw [hBrs]), (by rw [hal]; exact fun q hq ↦ by cases hq),
    (by rw [hbd]; exact fun q hq ↦ by cases hq),
    fun a h ↦ h.elim (fun h ↦ .inl (covered_all (gC_gok _ _ _ _ _) hcv h)) (fun h ↦ .inr (.inl h)), ?_⟩
  · have hr6 : r < 6 := by
      rcases Nat.lt_or_ge r 6 with h6 | h6
      · exact h6
      · have : (A.regions g)[r]? = some (x, n') := hr
        rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at this; cases this
    obtain ⟨hm0, hn0, hs0⟩ := I.cut_base hS hA hstd hr hr6 hi
    rw [stdL_region_eq hA hstd hr6] at hr
    exact miss hm0 hn0 (I.base_not_blocks hS (List.mem_of_getElem? hr) hi) hs0 (h.imp_right (Or.imp_right Or.inl))
  rw [hgC]
  refine ⟨hdf2, hK, hg26, ⟨σ', ⟨hpost.rtAt, hrt.2.1.trans hhk, hpost.threads.1.trans hrt.2.2.1,
      hpost.threads.2.trans hrt.2.2.2⟩, fun a ho ↦ ?_, hl1',
    ⟨fun x hx hxb ↦ ?_, fun x hx ↦ hl2.2 x (List.mem_of_mem_erase (hl ▸ hx))⟩, fun x hx ↦ ?_, ⟨fun i hi ↦ hk2.getRt (fun h ↦ bmiss hi (h.elim .inl fun h ↦ .inr (.inr (.inl h)))) (hB.1 i hi), hB.2.1,
      fun i hi ↦ ⟨(hB.2.2 i hi).1, hpost.2.2.1.1 _ hl1' i hi⟩⟩⟩, fun i hi t ht ↦ ?_, fun u hu ↦ ?_⟩
  · rcases hpost.2.2.2.2.1 a ho with h | h | h
    · exact hown a h
    · exact (hk0.isNoneRt h).elim (fun h ↦ h.imp_right .inr) fun h ↦ .inr (.inl h)
    · exact .inr (.inr ⟨(p, n), hpn, h⟩)
  · rw [hl]
    exact (List.mem_erase_of_ne fun he ↦ hxb (by rw [he]; exact hpn)).mpr (hl2.1 x hx hxb)
  · rw [hl]
    have e : List.drop (s + 1) (fb b) = List.drop 1 (List.drop s (fb b)) := by rw [List.drop_drop]
    have hx' := hx
    rw [List.mem_filter, e] at hx'
    exact (List.mem_erase_of_ne (hne hx)).mpr (hl3 x (List.mem_filter.mpr ⟨List.drop_subset _ _ hx'.1, hx'.2⟩))
  · have h := hrows i hi t ht
    rw [E_toBytes_length] at ht
    rw [addr_add] at h ⊢
    rw [← h]
    exact hframe _ (bmiss (show 24 * i + t < 1536 * nG ly by omega))
  · have hnw := (I.region (state_mem m0 ly b)).1.1
    refine UsizeAt.of_eq (hws' u hu) fun t ht ↦ hframe _ ?_
    rw [off, addr_add]
    obtain ⟨hm0, hn0, hb0, -⟩ := I.state_facts (i := 8 * u + t) (by omega)
    exact miss hm0 hn0 hb0 (.inr (I.not_stack (state_mem m0 ly b) (show 8 * u + t < 104 by omega)))

/-- **A state's word a free's cut has not written**, loaded: as at the entry. -/
theorem Inp.f_load (hS : 256 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtF k S σ0 m0 b A P g st) (hstd : StdL A = true) {lo : Nat}
    (hd : ∀ q ∈ A.dirty, q = (0, 0, 256) ∨ q = (1, 0, lo)) (hlo : lo ≤ 104) {o v : Nat} (ho : lo ≤ o)
    (ho8 : o + 8 ≤ 104) (hu : UsizeAt m0.dmem (off (reg m0 .rdi) o) v) :
    (A.envAt k g st.data).load 1 o 8 = BitVec.ofNat 64 v := by
  have hb1 : (A.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 104) := by
    rw [stdL_region_eq hA hstd (by decide)]; rfl
  have hnw := (I.region (state_mem m0 ly b)).1.1
  unfold NoWrap at hnw
  simp only at hnw
  have hkeep : ∀ t < 8, st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (o + t)) =
      m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (o + t)) := fun t ht ↦ by
    obtain ⟨hm0, hn0, hb0, -⟩ := I.state_facts (i := o + t) (by omega)
    refine hA.frame _ fun h ↦ ?_
    rcases h with h | h | h | h
    · rcases I.lim_F hS hA hstd (lo := 0) hlo hd h with h | ⟨i, -, hi, he⟩
      · exact I.not_stack (state_mem m0 ly b) (show o + t < 104 by omega) (I.frame_scratch hS h).2
      · have := congrArg BitVec.toNat he
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
        omega
    · rcases h with h | h
      · exact hn0 h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm0; cases hm0
    · rcases h with h | h
      · exact I.not_out hn0 (I.not_stack (state_mem m0 ly b) (show o + t < 104 by omega)) h
      · exact hb0 h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm0; cases hm0
  have hu' : UsizeAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) v :=
    UsizeAt.of_eq hu fun t ht ↦ by rw [addr_add]; exact hkeep t ht
  rw [load_word (fun t ht ↦ ?_), Env.base_eq hb1]
  · exact word_of_usizeAt hu'
  · show (st.data.dmem.get? _).isSome = true
    rw [Env.base_eq hb1, bytes_of_usizeAt hu' t ht]
    rfl

omit I in
/-- A free's cut, its block not freed. -/
theorem AtF.skip {A : Cut2} {s w : Nat} (hA : AtF k S σ0 m0 b A (PF rt σ0 m0 ly b s w) g st) :
    AtF k S σ0 m0 b A (PF rt σ0 m0 ly b (s + 1) w) g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, pf_skip hA.p⟩

omit I in
/-- The state's capacity word `o`, nonzero: its block's size is positive. -/
theorem cap_pos {E : Env} {o v : Nat} (hl : E.load 1 o 8 = BitVec.ofNat 64 v) (hv : v < 2 ^ 64)
    (hc : (SBool.cmp .eq .W64 (.load 1 o 8) (.lit 0)).eval E = false) : 0 < v := by
  change CmpOp.apply .eq .W64 (E.load 1 o 8) (BitVec.ofNat 64 0) = false at hc
  rw [hl, eq_ofNat hv (by decide)] at hc
  simp only [decide_eq_false_iff_not] at hc
  omega

omit I in
/-- The leaf's RSP at a free's call: the frame's base. -/
theorem f_rsp {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtF k S σ0 m0 b A P g st)
    (hstd : StdL A = true) {Sy : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) Sy d)
    (hr : Sy.reg .rsp = some (.ptr 0 0)) : rspOf d = rspOf m0 - BitVec.ofNat 64 256 := by
  have hb0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 256, 264) := by
    rw [stdL_region_eq hA hstd (by decide)]; rfl
  rw [show rspOf d = _ from hm.regs .rsp (.ptr 0 0) hr]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq hb0]
  exact BitVec.add_zero _

end

end

end ProverAsm.Bus.X64.LeaveGroups
