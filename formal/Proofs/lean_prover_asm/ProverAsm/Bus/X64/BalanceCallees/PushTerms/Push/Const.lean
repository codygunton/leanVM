module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Exit

/-!
# `leaf::push_terms`: writes to the frame and the constant, and the `Const` arm

`acc_write`: the terms and the runtime across writes to the scratch stack and the constant (`Acc`), the
constant's new bytes given. `acc_frame`: across writes to the scratch stack only.

`const_step`: the `Const(v)` arm (17) sums `w · v` into the constant, limb by limb (`const_w`), and goes to
`done` with the model's `pushTerms`.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord pushTerms)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Bus.LeafPushTerms (jumpTargets)
open ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm (ww_of_edge limbW limbW_add eBytes_usize eBytes_of)
open ProverAsm.Bus.X64.Coarsen (df_leaf load_usize)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-! ## Words of `K` and `E` -/

theorem kBytes_eq (x : K) : x.toBytes = (List.range 8).map (Sym.byteOf x.lane.toBitVec) := by
  simp only [K.toBytes]
  rw [← NativeRustcX64.Hasher.wordBytes_ofBitVec]

/-- A `K`'s bytes, a `usize`. -/
theorem kBytes_usize {d : DataMem} {a : BitVec 64} {x : K} (h : BytesAt d a x.toBytes) :
    UsizeAt d a x.lane.toBitVec.toNat :=
  ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi => by
    rw [kBytes_eq] at h
    rw [h i (by simpa using hi)]
    simp

/-- Limb `l` of `w · v`, `v` in the base field. -/
theorem limbW_mul (w : E) (v : K) {l : Nat} (hl : l < 3) :
    limbW (w * ofK v) l =
      (K.ofLane (UInt64.ofBitVec (limbW w l)) * K.ofLane (UInt64.ofBitVec v.lane.toBitVec)).lane.toBitVec := by
  obtain ⟨h0, h1, h2⟩ := mul_limb w v
  match l, hl with
  | 0, _ =>
    show (w * ofK v).c0.lane.toBitVec = _
    rw [h0, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]; rfl
  | 1, _ =>
    show (w * ofK v).c1.lane.toBitVec = _
    rw [h1, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]; rfl
  | 2, _ =>
    show (w * ofK v).c2.lane.toBitVec = _
    rw [h2, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]; rfl

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host] {k : Nat} {rt : Runtime} {SS : Nat} {σ0 : RtState} {c : Coord} {w : E} {pub : Nat}
  {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop} {m0 : MachineData}

/-- A cut's region of a register's entry value. -/
theorem reg_region {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap A P g st) {j : Nat} {r : Reg64} {n : Nat}
    (hrs : A.rs[j]? = some (r.idx, n)) : (A.envAt k g st.data).regions[j]? = some (reg m0 r, n) := by
  show (A.regions g)[j]? = _
  rw [Cut.regions_get, hrs]
  show some (g r.idx, n) = _
  rw [hA.fixed.regs r]

namespace Facts
variable (h : Facts rt SS σ0 c w pub ts kc tp cap inputs m0)
include h

/-- The constant's bytes are bytes the function only reads (it writes them only through its cuts). -/
theorem r8_mine {a : BitVec 64} (ha : InRange (reg m0 .r8) 24 a) : MineF σ0 SS m0 (Xv m0 tp cap) a := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ha
  exact h.mine_k hi

/-- The terms' count is within the buffer's capacity. -/
theorem size_le' {d : DataMem} {tp' : BitVec 64} {cap' : Nat} {ts' : Array Term}
    (hT : TermsAt d (reg m0 .rcx) tp' ts') (hU : UsizeAt d (reg m0 .rcx) cap') : ts'.size ≤ cap' := by
  obtain ⟨⟨cp, h0, -, -, hle, -⟩, -⟩ := hT
  have := usize_unique' h0 hU
  omega

/-- **Across writes to the scratch stack and the constant**: the terms and the runtime kept, the constant `x`. -/
theorem acc_write {r : Array Term × E} {d d' : MachineData} (hacc : Acc rt σ0 m0 tp cap r d)
    (hso : SameOutside d.dmem d'.dmem (fun a => scratch m0 SS a ∨ InRange (reg m0 .r8) 24 a))
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false) {x : E} (hx : BytesAt d'.dmem (reg m0 .r8) x.toBytes) :
    Acc rt σ0 m0 tp cap (r.1, x) d' := by
  obtain ⟨-, σ, tp', cap', hσ, hB, hno, -⟩ := hacc
  obtain ⟨hT, hU, hl, hsame, hsrc, hkeep⟩ := hB
  have hX : ∀ a, Xv m0 tp cap a → ¬(scratch m0 SS a ∨ InRange (reg m0 .r8) 24 a) := fun a ha hR =>
    hR.elim (fun hs => h.x_off a ha (scratch_ret hs)) fun hr => (h.r8_mine hr).2.2.2 ha
  have hS : ∀ a, Src σ0 m0 tp cap a → ¬(scratch m0 SS a ∨ InRange (reg m0 .r8) 24 a) := fun a ha hR =>
    hR.elim (fun hs => h.src_off ha (scratch_ret hs)) fun hr => Facts.src_not_mine ha (h.r8_mine hr)
  have hvec : ∀ i < 24, d'.dmem.get? (reg m0 .rcx + BitVec.ofNat 64 i) = d.dmem.get? (reg m0 .rcx + BitVec.ofNat 64 i) :=
    fun i hi => hso _ (hX _ (.inl (ProverAsm.Commit.X64.inRange_add _ hi)))
  have hle := h.size_le' hT hU
  refine ⟨hdf, σ, tp', cap', hσ.frame hso hk (fun a hR ho => ?_) (fun l hl i hi hR => ?_),
    ⟨TermsAt.move' hT hvec fun i hi => hso _ (hS _ (hsrc i (by simp only at hi; omega))),
      ProverAsm.Bus.X64.UsizeAt.of_eq hU fun i hi => hvec i (by omega), hl, hsame, hsrc, hkeep⟩, hno, hx⟩
  · rcases hR with hs | hr
    · exact hσ.not_stack h.rt h.x_off (scratch_ret hs) ho
    · exact hno a ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hr⟩ ho
  · rcases hR with hs | hr
    · exact h.rt.2.2.2.2.2 l hl i hi (scratch_ret hs)
    · exact (h.regs.1 (reg m0 .r8, 24) (by simp)).2.2 l hl i hi hr

/-- **Across writes to the scratch stack only.** -/
theorem acc_frame {r : Array Term × E} {d d' : MachineData} (hacc : Acc rt σ0 m0 tp cap r d)
    (hso : SameOutside d.dmem d'.dmem (scratch m0 SS)) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false) :
    Acc rt σ0 m0 tp cap r d' := by
  obtain ⟨-, -, -, -, -, -, -, hK⟩ := id hacc
  have := h.acc_write hacc (hso.mono fun a ha => .inl ha) hk hdf (x := r.2) fun i hi => by
    rw [eBytes_length] at hi
    rw [hso _ fun hs => (h.mine_k hi).2.2.1 (scratch_ret hs)]
    exact hK i (by rw [eBytes_length]; exact hi)
  exact this

/-! ## `Const` -/

/-- `Const`'s loads: limb `l` of `w`, of the constant, and `v`. -/
theorem const_loads (hS : 112 ≤ SS) {v : K} (hc : c = .const v) {r : Array Term × E} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap aConst (fun _ d => Acc rt σ0 m0 tp cap r d) g st)
    {l : Nat} (hl : l < 3) :
    (aConst.envAt k g st.data).load 1 (8 * l) 8 = limbW w l ∧
      (aConst.envAt k g st.data).load 2 (8 * l) 8 = limbW r.2 l ∧
      (aConst.envAt k g st.data).load 4 8 8 = v.lane.toBitVec := by
  subst hc
  have hd : ∀ a, InLim (aConst.envAt k g st.data) aConst.dirty a → scratch m0 SS a ∨ InRange (reg m0 .r8) 24 a :=
    fun a ha => .inl (inLim_scratch h.rt hS hA rfl (l := [(0, 0, 112)]) (by decide) ha)
  obtain ⟨-, ⟨⟨hnW, -⟩, -⟩, ⟨⟨hnK, -⟩, -⟩, -, -, -, -, -, -, -, -, hWK, -⟩ := h.reg_parts
  obtain ⟨-, -, -, -, -, -, -, hK⟩ := hA.p
  refine ⟨(load_usize (reg_region hA (j := 1) (r := .rsi) rfl) ?_).trans (ofNat_toNat64 _),
    (load_usize (reg_region hA (j := 2) (r := .r8) rfl) (eBytes_usize hK hl)).trans (ofNat_toNat64 _),
    (load_usize (reg_region hA (j := 4) (r := .rdi) rfl) ?_).trans (ofNat_toNat64 _)⟩
  · refine ProverAsm.Bus.X64.UsizeAt.of_eq (eBytes_usize h.hw hl) fun i hi => ?_
    rw [addr_add]
    exact h.keep_at hA hd (h.mine_w (by omega)) fun hr =>
      Apart.not_inRange hWK hnW hnK (show 8 * l + i < 24 by omega) hr
  · have hcv := h.coord.2
    refine ProverAsm.Bus.X64.UsizeAt.of_eq (a := reg m0 .rdi + BitVec.ofNat 64 8) (kBytes_usize hcv) fun i hi => ?_
    rw [addr_add]
    exact h.keep_at hA hd (h.mine_coord (by simp only [csize]; omega)) (h.coord_not_k (by simp only [csize]; omega))

/-- **The `Const(v)` arm**: `w · v` summed into the constant, to `done`. -/
theorem const_step (hp : Placed pcode k) (hS : 112 ≤ SS) {v : K} (hc : c = .const v) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap aConst (fun _ d => Acc rt σ0 m0 tp cap (ts, kc) d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP k m0 σ0 SS tp cap done
      (fun _ d => Acc rt σ0 m0 tp cap (pushTerms pub w c (ts, kc)) d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wConst ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hso := (hm.sameOutside_within hA.wf (ww_of_edge const_done)).mono fun a ha =>
    h.lim_cases hS hA rfl (j := 2) rfl ha
  have hb2 : (aConst.envAt k g st.data).regions[2]? = some (reg m0 .r8, 24) := reg_region hA (j := 2) (r := .r8) rfl
  have hval : ∀ l < 3, ((if l = 2 then limbSk (wl 2) (.load 4 8 8) (.load 2 16 8)
      else limbVk (wl 0) (wl 1) (.load 4 8 8) l (wl l) (.load 2 (8 * l) 8)).eval (aConst.envAt k g st.data)) =
      limbW (kc + w * ofK v) l := fun l hl => by
    obtain ⟨e1, e2, e3⟩ := h.const_loads hS hc hA hl
    have e2' : (aConst.envAt k g st.data).load 2 (8 * l) 8 = limbW kc l := e2
    rw [limbW_add, limbW_mul w v hl, ← e1, ← e2', ← e3]
    match l, hl with
    | 0, _ => exact eval_limbVk (j := 0) (by decide) rfl
    | 1, _ => exact eval_limbVk (j := 1) (by decide) rfl
    | 2, _ => exact eval_limbSk
  have hx : BytesAt st'.data.dmem (reg m0 .r8) (kc + w * ofK v).toBytes := eBytes_of fun l hl i hi => by
    have := ProverAsm.Bus.X64.word_at hm hb2 (off := 8 * l) (by omega) (const_w l hl) i hi
    rw [addr_add, hval l hl] at this
    exact this
  have hP : Acc rt σ0 m0 tp cap (ts, kc + w * ofK v) st'.data :=
    h.acc_write hA.p hso hk ((df_leaf hm).trans hA.p.1) hx
  subst hc
  exact .done _ ⟨_, hA.next (B := done) hm hpc const_done (fresh2_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) const_cov h)) fun h => h.elim) hP⟩

end Facts

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push
