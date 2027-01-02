module

public import ProverX64V3Clmul.Whir.FillStrips.Sort

/-!
# The sparse transform's first pass: the blocks are sorted

- `callSort`: **`21` blocks or more**: the call of the standard library's sort, from its contract `SortUsizeIn`.
- `sorted`: from all blocks (`cK`) to the sorted ones (`cR`); a single block needs neither sort nor removal (`AtU`).
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off toNat_sub)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut reg_sub tw)

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool} {d : DataMem} {b1 b2 b3 : BitVec 64 × Nat} {w s : Nat} {g : Nat → BitVec 64} {T : Array E}

variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k Q : Nat} {st st1 : MachineState}

/-- **The call of `ipnsort<usize>`.** -/
theorem callSort (h : Hd A D c m S b1 b2 b3 w d) (hq : SortUsizeIn rt Q) (hSQ : 1136 + Q ≤ S) (h21 : 21 ≤ cnt' D w)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cK 54 s (pd b)) (fun g d ↦ Dn D c b1 b2 b3 w g ∧ ShM A D c b1 b3 w s T (cnt' D w) d) g st) {SS : SState}
    (hm : Match ((cK 54 s (pd b)).envAt k g st.data) SS st1.data) (hpc : Stop.Ok ((cK 54 s (pd b)).envAt k g st.data) k st1 (.call ProverAsm.Contract.Sort.ipnsortUsizeLabel 1958))
    (hco : callOk (L (pd b)) [] (cK 54 s (pd b)) (cRs s (pd b)) SS = true) (hrsp : SS.reg .rsp = some (.ptr 0 0)) (hrdi : SS.reg .rdi = some (v 52)) (hrsi : SS.reg .rsi = some (v 54)) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cRs s (pd b)) (fun g d ↦ Dn D c b1 b2 b3 w g ∧ SoM A D c b1 b3 w s T (cnt' D w) d) g st) st1 := by
  have hcl := h.cl2 (ids := ids) (tb := tb) b
  have hok := hcl.ok h.sg2
  have hn := h.cnt.2.2.1
  have z3 := h.z3
  have htop := h.top
  have N1 := (h.sg.blk b1 (by simp)).1
  have N3 := (h.sg.blk b3 (by simp)).1
  have sK : Shape (L (pd b)) [] [] (cK 54 s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have r1 := rsp_base hA sK hm hrsp
  have hF : (L (pd b)).F ≤ 1136 := by cases b <;> decide
  obtain ⟨hstk, hsc⟩ := callStk hok hA hm r1 (show (L (pd b)).F + Q ≤ S by omega)
  obtain ⟨hD, hM⟩ := hA.p.p
  have e1 : reg st1.data .rdi = b3.1 := (hm.regs .rdi _ hrdi).trans hD.g52
  have e2 : (reg st1.data .rsi).toNat = cnt' D w := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show (g 54).toNat = _
    rw [hD.g54, toNat_ofNat_of (by omega)]
  have hco' := hco
  simp only [FnWalk.callOk, callOk2, Bool.and_eq_true] at hco'
  have hlim : writesWithin SS [(0, 0, (L (pd b)).F)] = true := hco'.1.1.1.1.1.1.2
  -- the walk to the call wrote the frame only
  have hw1 : ∀ q, ¬ scratch m S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hm.sameOutside_within hA.wf hlim q fun hl ↦ hq (hok.limF sK hA.fixed hl)
  have offS : ∀ q, (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Fix q ∨ (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Own q → ¬ scratchRet m S q :=
    fun q hq hs ↦ hq.elim (hok.off q hs).1 (hok.off q hs).2
  have offs : ∀ q, (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Fix q ∨ (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d).Own q → ¬ scratch m S q :=
    fun q hq hs ↦ offS q hq (LibcWitness.scratch_scratchRet hs)
  have hb17 : (g 17).toNat + (L (pd b)).F = (rspOf m).toNat := hok.fb hA.fixed
  have low : ∀ q, scratch st1.data Q q → (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (g 17).toNat := fun q hq ↦ by
    have h1 := hstk.1
    have h2 := hstk.2.1
    have h5 := (inRange_iff (by rw [toNat_sub h1]; omega)).1 hq
    rw [toNat_sub h1, r1] at h5
    rw [r1] at h1
    exact ⟨((hok.scrR q).1 (hsc q (LibcWitness.scratch_scratchRet hq))).1, by omega⟩
  have in3 : ∀ q, InRange (reg st1.data .rdi) (8 * cnt' D w) q → InRange b3.1 b3.2 q := fun q hq ↦ by rw [e1] at hq; rw [z3]; exact hq
  let xs : List Nat := (List.range (cnt' D w)).map fun i ↦ lp' D w i / 2 ^ (s + 1)
  have hx : xs.length = cnt' D w := by simp [xs]
  have lt10 : ∀ i < cnt' D w, lp' D w i / 2 ^ (s + 1) < 2 ^ 64 := fun i hi ↦ by
    have := (own_at h.clm.inv.fit (w := w) (i := i) (by unfold cnt' at hi; omega)).2.2
    have := Nat.div_le_self (lp' D w i) (2 ^ (s + 1)); omega
  have hnat : NatsAt st1.data.dmem (reg st1.data .rdi) xs := fun i hi ↦ by
    rw [hx] at hi
    have h1 := hM.bl i hi
    rw [toNat_ofNat_of (lt10 i hi)] at h1
    rw [e1, show xs.getD i 0 = lp' D w i / 2 ^ (s + 1) by simp [xs, List.getD_eq_getElem?_getD, hi]]
    exact h1.of_agree fun j hj ↦ hw1 _ (offs _ (.inr (.inr ⟨b3, by simp, (in_blk N3 (by omega) hj).1⟩)))
  have got := h.clm.got "memcpy" (by simp)
  have gF : ∀ q, InRange (gotAddr "memcpy") 8 q → Fix2 A D b2 q := fun q hq ↦ .inl (.inr ⟨"memcpy", by simp, hq⟩)
  have hgot : WordAt st1.data.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat := got.1.of_agree fun j hj ↦ by
    have hf := gF (gotAddr "memcpy" + BitVec.ofNat 64 j) ((inRange_iff got.2).2 (by rw [toNat_off got.2 hj]; omega))
    have hf' : Fixs A D (gotAddr "memcpy" + BitVec.ofNat 64 j) := .inr ⟨"memcpy", by simp, (inRange_iff got.2).2 (by rw [toNat_off got.2 hj]; omega)⟩
    exact ((hw1 _ (offs _ (.inl hf))).trans (hA.p.fix _ hf)).trans (h.sg.fix _ hf')
  have hrule : CallRule st1.data := by
    have hb : (g 17).toNat + (L (pd b)).F = (rspOf m).toNat := hok.fb hA.fixed
    have h1 := h.clm.h16
    have h2 : (L (pd b)).F % 16 = 0 := by cases b <;> rfl
    exact ⟨by rw [r1]; omega, hm.df.trans hA.p.df⟩
  have hrun := hq st1.data xs (fun q ↦ (InRange (reg st1.data .rdi) (8 * xs.length) q ∨ scratchRet st1.data Q q) ∨ InRange (gotAddr "memcpy") 8 q)
    (fun q ↦ InRange (reg st1.data .rdi) (8 * xs.length) q ∨ scratchRet st1.data Q q) (by rw [hx]; exact h21) (by rw [hx]; exact e2) hnat (by rw [hx, e1]; omega) (by rw [hx]; omega) hstk hrule hgot got.2
    (fun q hs ↦ ⟨fun hq ↦ by rw [hx] at hq; exact offS q (.inr (.inr ⟨b3, by simp, in3 q hq⟩)) (hsc q hs), fun hq ↦ offS q (.inl (gF q hq)) (hsc q hs)⟩)
    (fun q hq hg ↦ by rw [hx] at hq; exact hok.apart q (gF q hg) (.inr ⟨b3, by simp, in3 q hq⟩)) (fun q hq ↦ ⟨.inl hq, hq⟩) (fun q hq ↦ .inr hq)
  obtain ⟨hpc1, hret⟩ := hpc
  obtain ⟨d1, pc1⟩ := st1
  obtain rfl : pc1 = _ := hpc1
  have hR : ∀ q, (InRange (reg d1 .rdi) (8 * xs.length) q ∨ scratchRet d1 Q q) ∨ InRange (gotAddr "memcpy") 8 q → AllocRd S (RS2 A D c ids tb b2) (fillW A D c) { m with dmem := d } [b3, b1] q := fun q hq ↦ by
    rcases hq with (hq | hq) | hq
    · rw [hx] at hq; exact hcl.sub_rd (d := d) (.inr (.inl (.inr ⟨b3, by simp, in3 q hq⟩)))
    · exact hcl.sub_rd (bs := [b3, b1]) (d := d) (.inr (.inr (hsc q hq)))
    · exact hcl.sub_rd (bs := [b3, b1]) (d := d) (.inl (gF q hq))
  have hWr : ∀ q, InRange (reg d1 .rdi) (8 * xs.length) q ∨ scratchRet d1 Q q → AllocWr S (fillW A D c) { m with dmem := d } [b3, b1] q := fun q hq ↦ by
    rcases hq with hq | hq
    · rw [hx] at hq; exact hcl.sub_wr (d := d) (.inl (.inr ⟨b3, by simp, in3 q hq⟩))
    · exact hcl.sub_wr (bs := [b3, b1]) (d := d) (.inr (hsc q hq))
  have hrun : Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) _ _ := Eventually.of_imp (fun s P hs ↦ runStepIn_mono hR hWr hs) hrun
  refine Eventually.monoR hrun fun st2 hst2 ↦ ?_
  obtain ⟨hpc2, hsp2, hsv, hdf, hkp, hso, ys, y1, y2, y3⟩ := hst2
  rw [hx] at hso
  have hmem : ∀ q, ¬ scratch m S q → ¬ InRange b3.1 b3.2 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦
    (hso q fun hq ↦ hq.elim (fun hq ↦ h2 (in3 q hq)) fun hq ↦ h1 ((hok.scr q).2 ⟨(low q hq).1, Nat.lt_of_lt_of_le (low q hq).2 (Nat.le.intro hb17)⟩)).trans (hw1 q h1)
  refine ⟨_, callL hok hcl.con hA sK (show Shape (L (pd b)) [] [] (cRs s (pd b)) from sCut) (by simp) hm hco (hpc2.trans hret) hsp2 hdf hsv.1 hkp (fun q h1 h2 ↦ hso q fun hq ↦ ?_) rfl rfl fun _ ↦ ⟨?_, ?_, ?_⟩⟩
  · rcases hq with hq | hq
    · exact h1 (.inr ⟨b3, by simp, in3 q hq⟩)
    · exact h2 (low q hq)
  · have e : gC [] [] [] ((cK 54 s (pd b)).envAt k g st.data) st2.data = g := funext fun _ ↦ rfl
    rw [e]; exact hD
  · have hX : ∀ q, InLim ((cK 54 s (pd b)).envAt k g st.data) [] q → InRange b3.1 b3.2 q := fun q ⟨_, h, _⟩ ↦ by cases h
    obtain ⟨p1, p2⟩ := h.sg2.keep (d0 := st.data.dmem) (d' := st2.data.dmem) hcl (b := b3) (by simp) (X := InRange b3.1 b3.2) (fun _ h ↦ h) hmem
    have hp := h.sg2.pos b1 (by simp)
    have z1 := h.z1
    refine ⟨hM.kd.of h.clm (Nat.le_of_lt h.lt) p1, wa_keep hM.dw N1 (by omega) (p2 b1 (by simp) fun e ↦ ?_)⟩
    have := (List.pairwise_cons.1 h.sg2.apart).1 b1 (by simp)
    rw [e] at this hp; unfold Apart at this; omega
  · have hyl : ys.length = cnt' D w := y1.length_eq.trans hx
    have hlt : ∀ i < cnt' D w, ys.getD i 0 < 2 ^ 64 := fun i hi ↦ ChunkWalk.word_lt (y3 i (by omega))
    refine ⟨fun i ↦ BitVec.ofNat 64 (ys.getD i 0), ?_, fun a b' hab hb ↦ ?_, fun i hi ↦ ?_⟩
    · have e1 : (List.range (cnt' D w)).map (fun i ↦ BitVec.ofNat 64 (ys.getD i 0)) = ys.map (BitVec.ofNat 64) := by
        refine List.ext_getElem (by simp [hyl]) fun i h1 h2 ↦ ?_
        have hi : i < ys.length := by simpa using h2
        simp [List.getD_eq_getElem?_getD, hi]
      have e2 : (List.range (cnt' D w)).map (blW D w s) = xs.map (BitVec.ofNat 64) := by simp [xs, List.map_map, Function.comp_def]
      unfold Pm; rw [e1, e2]; exact y1.map _
    · show (BitVec.ofNat 64 (ys.getD a 0)).toNat ≤ (BitVec.ofNat 64 (ys.getD b' 0)).toNat
      rw [toNat_ofNat_of (hlt a (by omega)), toNat_ofNat_of (hlt b' hb), List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact List.pairwise_iff_getElem.mp y2 a b' (by omega) (by omega) hab
    · have := y3 i (by omega)
      rw [show reg d1 .rdi = b3.1 from e1] at this
      show WordAt _ _ 8 (BitVec.ofNat 64 (ys.getD i 0)).toNat
      rw [toNat_ofNat_of (hlt i hi)]; exact this

/-- **The sorted blocks are the model's.** -/
theorem sorted_eq (h : Hd A D c m S b1 b2 b3 w d) {F : Nat → BitVec 64} (h1 : Pm D w s F) (h2 : Ord F (cnt' D w)) :
    (List.range (cnt' D w)).map (fun i ↦ (F i).toNat) = ((locL D w).map (· >>> (s + 1))).mergeSort := by
  have e : (List.range (cnt' D w)).map (fun i ↦ (F i).toNat) = ((List.range (cnt' D w)).map F).map BitVec.toNat := by simp [List.map_map, Function.comp_def]
  have hp : ((List.range (cnt' D w)).map (fun i ↦ (F i).toNat)).Perm ((locL D w).map (· >>> (s + 1))) := by
    rw [e, h.loc_eq]
    refine (h1.map BitVec.toNat).trans (List.Perm.of_eq ?_)
    rw [List.map_map]
    refine List.map_congr_left fun i hi ↦ ?_
    have hi := List.mem_range.1 hi
    have := (own_at h.clm.inv.fit (w := w) (i := i) (by unfold cnt' at hi; omega)).2.2
    have := Nat.div_le_self (lp' D w i) (2 ^ (s + 1))
    exact toNat_ofNat_of (by omega)
  refine (hp.trans (List.mergeSort_perm _ _).symm).eq_of_pairwise (le := (· ≤ ·)) (fun a b' _ _ ↦ Nat.le_antisymm) ?_ (le_sorted _)
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map, List.length_range] at hj
  simpa using h2 i j hij hj

/-- **From all blocks to the sorted ones.** -/
theorem sorted (hp : Placed code k) (h : Hd A D c m S b1 b2 b3 w d) (hs : s < 10) (hq : SortUsizeIn rt Q) (hSQ : 1136 + Q ≤ S) (hA : AtK A D c m S k b b1 b2 b3 d w s T st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (fun st ↦ 2 ≤ cnt' D w ∧ AtR A D c m S k b b1 b2 b3 d w s T st ∨ AtU A D c m S k b b1 b2 b3 d w s T st) st := by
  obtain ⟨g, hA⟩ := hA
  have C := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have hc := h.cnt
  have sK : Shape (L (pd b)) [] [] (cK 54 s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hD, hM⟩ := hA.p.p
  have c2 : two.eval ((cK 54 s (pd b)).envAt k g st.data) = !decide (cnt' D w < 2) := congrArg (!·) (lt_eval (env := (cK 54 s (pd b)).envAt k g st.data) (s := v 54) hD.g54 (y := 2) rfl (by omega) (by decide))
  have cb : big.eval ((cK 54 s (pd b)).envAt k g st.data) = !decide (cnt' D w < 21) := congrArg (!·) (lt_eval (env := (cK 54 s (pd b)).envAt k g st.data) (s := v 54) hD.g54 (y := 21) rfl (by omega) (by decide))
  -- one block
  have one : cnt' D w = 1 → bls D w s = [lp' D w 0 / 2 ^ (s + 1)] := fun e ↦ by
    unfold bls
    rw [h.loc_eq, e, show List.range 1 = [0] from rfl, List.map_singleton, List.mergeSort_singleton]; rfl
  have hf : cnt' D w = 1 → (half54 (v 54) s).eval ((cK 54 s (pd b)).envAt k g st.data) = decide (1024 < 2 * ((bls D w s).length <<< (s + 1))) := fun e ↦
    (half_window (env := (cK 54 s (pd b)).envAt k g st.data) hs (h.bls hs).2.2 (x := v 54) (hD.g54.trans (by rw [e, one e]; rfl))).2
  refine C.run sK hA (by simp) noOwn (kK b s hs) trivial ⟨⟨rfl, fun ⟨_, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩,
    ⟨trivial, fun ⟨a1, a2, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
  · have a2 : ¬ cnt' D w < 21 := by simpa using cb.symm.trans a2
    simp only [callE, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, and_true] at hck
    obtain ⟨⟨hco, hrsp⟩, hrdi, hrsi⟩ := hck
    refine Eventually.bindR (callSort h hq hSQ (by omega) hA hm hpc hco hrsp hrdi hrsi) fun st2 ⟨g2, h2⟩ ↦ ?_
    obtain ⟨hD2, hM2⟩ := h2.p.p
    have sR : Shape (L (pd b)) [] [] (cRs s (pd b)) := sCut
    refine C.run sR h2 (by simp) noOwn (kRs b s hs) trivial ⟨⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
    exact .done _ (.inl ⟨by omega, C.to (own := []) h2 sR noOwn (show Shape (L (pd b)) [] [] (cR s (pd b)) from sCut) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
      fun hk ↦ ⟨⟨hD2.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, hD2.g60⟩, hM2.toMm.keep0 h hk, hM2.ws.imp fun F hF ↦ ⟨hF.1, hF.2.1, blk0 h (Nat.le_refl _) hF.2.2 hk⟩⟩⟩)
  · have a1 : ¬ cnt' D w < 2 := by simpa using c2.symm.trans a1
    have sQ : Shape (L (pd b)) [] [(57, 8 * 2)] (cQ0 s (pd b)) := sCut
    refine Exists.elim (C.to hA sK noOwn sQ hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) (own3 h (o := 0) (hD.g52.trans (BitVec.add_zero _).symm) (by decide) (by omega)) (fun q hq ↦ ?_) (fun _ hq ↦ by cases hq)
      (P' := fun g d ↦ ((Bk D c b1 b2 b3 w g ∧ g 65 = BitVec.ofNat 64 (cnt' D w - 1)) ∧ g 57 = b3.1) ∧ SoM A D c b1 b3 w s T 1 d)
      fun hk ↦ ⟨⟨⟨hD.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, hD.g60⟩, hD.g52⟩, hM.toMm.keep0 h hk, blW D w s, List.Perm.refl _, fun a b' h1 h2 ↦ by omega, blk0 h (Nat.le_refl _) hM.bl hk⟩)
      fun g' h' ↦ Eventually.monoR (q0 C h hs (by omega) h') fun _ h ↦ .inl ⟨by omega, h⟩
    have hq : q ∈ [(v 52, 22, (0 : Int))] := hq
    rw [List.mem_singleton] at hq; subst hq
    exact (BitVec.add_zero _).symm
  · have a1 : cnt' D w = 1 := by have : cnt' D w < 2 := by simpa using c2.symm.trans a1
                                 omega
    have a2 := of_decide_eq_true ((hf a1).symm.trans a2)
    exact .done _ (.inr (.inr ⟨a2, C.to (own := []) hA sK noOwn (show Shape (L (pd b)) [] [] (cD s (pd b)) from sCut) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq)
      (fun _ hq ↦ by cases hq) fun hk ↦ ⟨hD.toBk.of fun _ _ ↦ rfl, hM.toMm.keep0 h hk⟩⟩))
  · have a1 : cnt' D w = 1 := by have : cnt' D w < 2 := by simpa using c2.symm.trans a1
                                 omega
    have a2 := of_decide_eq_false ((hf a1).symm.trans a2)
    have e1 := one a1
    refine .done _ (.inr (.inl ⟨by omega, C.to (own := []) hA sK noOwn (show Shape (L (pd b)) [] [] (cU s (pd b)) from sCut) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq)
      (fun _ hq ↦ by cases hq) fun hk ↦ ⟨⟨hD.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, hD.g54.trans (by rw [e1, a1]; rfl)⟩, hM.toMm.keep0 h hk, ?_⟩⟩))
    rw [e1]
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    exact blk0 h (Nat.le_refl _) hM.bl hk 0 (by omega)

#guard_axioms sorted

end

end ProverX64V3Clmul.Whir.FillStrips
