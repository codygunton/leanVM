module

public import ProverX64V3Clmul.Whir.Project.Body.FoldCalls
public import ProverX64V3Clmul.Whir.Project.Body.FoldChecks
import all ProverX64V3Clmul.Whir.Project.Body.FoldChecks
import all ProverX64V3Clmul.Whir.Project.Body.FoldWalks

/-!
# The closure of `Terms::project`: the passes over the columns of a block's fold

- `Acc`: the accumulators after `J` columns of eight, for one limb and one half of the rows. `acc_step`: a turn's values.
- `AtC`: before column `J`. `cols_lo`, `cols_hi`: the turns of `c3750` and of `c3857`.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Contract.Whir (nibbleTables)
open ProverAsm.Model.Whir.StackOpen (Projection rowFold)

@[expose] public section

/-- **The accumulators** after the first `8 J` columns: bit `e` of byte `c` of lane `w` of accumulator `b` is a bit of byte `b` of limb `kk` of row `hb + 8 w + c`. -/
def Acc (eL : Array E) (B : Array K) (kk hb J : Nat) (v : Nat → BitVec 64) : Prop :=
  ∀ b < 8, ∀ w < 4, ∀ c < 8, ∀ e < 8, (v (4 * b + w)).getLsbD (8 * c + e) = (limb (fS eL B J (hb + 8 * w + c)) kk).getLsbD (8 * b + e)

section
variable [Kraken.Labels] (x : Fx) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt)

/-- **Before column `J`** of limb `kk`, the rows from `hb` on. -/
structure AtC (s h : Nat) (P : Projection) (kk hb J : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  fo : AtFo y t o b s h P g d
  cols : Cols x (bk y t h) 128 d.dmem
  v146 : g 146 = y.nibp + BitVec.ofNat 64 (480 + 512 * kk)
  rows : Rows x y.ring.fold (bk y t h) kk hb d.dmem
  hJ : J < 128
  v143 : g 143 = BitVec.ofNat 64 (64 * J)
  v149 : g 149 = y.nibp + BitVec.ofNat 64 (1536 * J + 512 * kk)
  acc : Acc y.ring.fold (bk y t h) kk hb J fun i ↦ g (150 + i)

end

end

public section

theorem lit_lo : ∀ c < 8, ∀ i < 8, (BitVec.ofNat 64 0x0f0f0f0f0f0f0f0f).getLsbD (8 * c + i) = decide (i < 4) := by decide
theorem lit_hi : ∀ c < 8, ∀ i < 4, (BitVec.ofNat 64 1152657617789587455).getLsbD (8 * c + i) = true := by decide

section
variable [Kraken.Labels] {env : Env} {B : Array K} {eL : Array E} {J kk hb r w c b hf n o : Nat} {u : UInt8}

omit [Kraken.Labels] in
/-- The two nibbles of a column's byte. -/
theorem nib_of (h : ColB B J r u) : Nib B J 0 r (u.toNat % 16) ∧ Nib B J 1 r (u.toNat / 16) := by
  have hu := u.toNat_lt
  refine ⟨⟨by omega, fun t ht ↦ ?_⟩, ⟨by omega, fun t ht ↦ ?_⟩⟩
  · rw [show 16 = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and, h t (by omega)]; simp
  · rw [show 16 = 2 ^ 4 from rfl, Nat.testBit_div_two_pow, h (t + 4) (by omega), show 8 * J + (t + 4) = 8 * J + 4 * 1 + t by omega]

theorem col_bit (hc : c < 8) (hm : env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + 8 * w + (env.vars 143).toNat + c)) = some u) {i : Nat} (hi : i < 8) :
    ((colS o w).eval env).getLsbD (8 * c + i) = u.toNat.testBit i := by
  rw [← byte_bit _ hi]
  show (NativeRustcX64.Sym.byteOf (env.load 0 (o + 8 * w + (env.vars 143).toNat) 8) c).toNat.testBit i = _
  rw [byteOf_load hc (by decide), hm]; rfl

omit [Kraken.Labels] in
theorem nibS_get (hw : w < 4) : vlaneAt (nibS' o hf) w = if hf = 0 then .bin .and .W64 (colS o w) (.lit 0x0f0f0f0f0f0f0f0f) else
    .bin .and .W64 (.bin .and .W64 (.bin .shr .W64 (colS o w) (.lit 4)) (.lit 1152657617789587455)) (.lit 0x0f0f0f0f0f0f0f0f) := by
  unfold vlaneAt nibS'
  rw [List.getD_eq_getElem _ _ (by simpa using hw), List.getElem_map, List.getElem_range]

/-- **The bits of a shuffle's index.** -/
theorem nib_bits (hw : w < 4) (hc : c < 8) (hm : env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + 8 * w + (env.vars 143).toNat + c)) = some u) :
    (∀ i < 8, ((vlaneAt (nibS' o 0) w).eval env).getLsbD (8 * c + i) = (u.toNat % 16).testBit i) ∧ ∀ i < 8, ((vlaneAt (nibS' o 1) w).eval env).getLsbD (8 * c + i) = (u.toNat / 16).testBit i := by
  have hu := u.toNat_lt
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [nibS_get hw, ite_eq_left rfl]
    show (BinOp.apply .and .W64 _ (BitVec.ofNat 64 _)).getLsbD _ = _
    rw [and64, BitVec.getLsbD_and, lit_lo c hc i hi, col_bit hc hm hi, show 16 = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [nibS_get hw, ite_eq_right (by decide)]
    show (BinOp.apply .and .W64 (BinOp.apply .and .W64 (BinOp.apply .shr .W64 _ (BitVec.ofNat 64 4)) (BitVec.ofNat 64 _)) (BitVec.ofNat 64 _)).getLsbD _ = _
    rw [and64, and64, shr64 _ (by decide), BitVec.getLsbD_and, BitVec.getLsbD_and, lit_lo c hc i hi, BitVec.getLsbD_ushiftRight, show 16 = 2 ^ 4 from rfl, Nat.testBit_div_two_pow]
    by_cases h4 : i < 4
    · rw [lit_hi c hc i h4, decide_eq_true h4, Bool.and_true, Bool.and_true, show 4 + (8 * c + i) = 8 * c + (i + 4) by omega, col_bit hc hm (by omega)]
    · rw [decide_eq_false h4, Bool.and_false]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ i + 4)))).symm

/-- **A shuffle's byte** is an entry of the nibble tables. -/
theorem look_bit (hsz : eL.size = 1024) (hJ : J < 128) (hk : kk < 3) (hb : b < 8) (hh : hf < 2) (hw : w < 4) (hc : c < 8) (hn : n < 16)
    (hT : ∀ i < 512, env.mem0.get? (env.base 33 + BitVec.ofNat 64 i) = some ((nibbleTables eL).getD (1536 * J + 512 * kk + i) 0))
    (hm : ∀ i < 8, ((vlaneAt (nibS' o hf) w).eval env).getLsbD (8 * c + i) = n.testBit i) {e : Nat} (he : e < 8) :
    ((shufLaneSym (tabS b hf) (nibS' o hf) w).eval env).getLsbD (8 * c + e) =
      (limb (∑ t ∈ Finset.range 4, if n.testBit t then eL.getD (8 * J + 4 * hf + t) 0 else 0) kk).getLsbD (8 * b + e) := by
  have e1 : vlaneAt (tabS b hf) (2 * (w / 2) + n / 8) = .load 33 (64 * b + 32 * hf + 8 * (2 * (w / 2) + n / 8)) 8 := by
    unfold vlaneAt tabS
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  rw [shuf_bit hw hc he hn hm, e1, ← byte_bit _ he]
  show (NativeRustcX64.Sym.byteOf (env.load 33 _ 8) _).toNat.testBit e = _
  rw [byteOf_load (by omega) (by decide), hT _ (by omega), Option.getD_some,
    show 1536 * J + 512 * kk + (64 * b + 32 * hf + 8 * (2 * (w / 2) + n / 8) + n % 8) = 1536 * J + (64 * (8 * kk + b) + (32 * hf + (16 * (w / 2) + n))) by omega,
    tab_get eL (by omega) (by omega) hh (by omega), show (16 * (w / 2) + n) % 16 = n by omega, ProverAsm.Contract.Whir.byteOf, byte_toBytes _ (by omega), show (8 * kk + b) / 8 = kk by omega,
    show (8 * kk + b) % 8 = b by omega, byte_bit _ he]

/-- **A turn's accumulators.** -/
theorem acc_step (hsz : eL.size = 1024) (hJ : J < 128) (hk : kk < 3) (hT : ∀ i < 512, env.mem0.get? (env.base 33 + BitVec.ofNat 64 i) = some ((nibbleTables eL).getD (1536 * J + 512 * kk + i) 0))
    (h143 : env.vars 143 = BitVec.ofNat 64 (64 * J)) (hhb : hb ≤ 32) (hC : ∀ r < 64, ∃ u, env.mem0.get? (env.base 0 + BitVec.ofNat 64 (3744 + 64 * J + r)) = some u ∧ ColB B J r u)
    (hA : Acc eL B kk hb J fun i ↦ env.vars (150 + i)) : Acc eL B kk hb (J + 1) fun i ↦ (accS (3744 + hb) (i / 4) (i % 4)).eval env := by
  intro b hb' w hw c hc e he
  have hv : (env.vars 143).toNat = 64 * J := by rw [h143, toNat_ofNat_of (by omega)]
  obtain ⟨u, h1, h2⟩ := hC (hb + 8 * w + c) (by omega)
  rw [show 3744 + 64 * J + (hb + 8 * w + c) = 3744 + hb + 8 * w + (env.vars 143).toNat + c by rw [hv]; omega] at h1
  obtain ⟨n0, n1⟩ := nib_of h2
  obtain ⟨m0, m1⟩ := nib_bits (env := env) hw hc h1
  show ((accS (3744 + hb) ((4 * b + w) / 4) ((4 * b + w) % 4)).eval env).getLsbD _ = _
  rw [show (4 * b + w) / 4 = b by omega, show (4 * b + w) % 4 = w by omega]
  show (BinOp.apply .xor .W64 _ (BinOp.apply .xor .W64 _ (env.vars (150 + 4 * b + w)))).getLsbD _ = _
  rw [xor64, xor64, BitVec.getLsbD_xor, BitVec.getLsbD_xor, look_bit hsz hJ hk hb' (by decide) hw hc n1.lt hT m1 he, look_bit hsz hJ hk hb' (by decide) hw hc n0.lt hT m0 he,
    Nat.add_assoc 150, hA b hb' w hw c hc e he, fS_step eL B J _ n0 n1, limb_add, limb_add, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  generalize BitVec.getLsbD _ _ = p
  generalize BitVec.getLsbD _ _ = q
  generalize BitVec.getLsbD _ _ = r
  cases p <;> cases q <;> cases r <;> rfl

end

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {s h : Nat} {P : Projection} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- The nibble tables of the ring. -/
theorem Tk.nibIn (T : Tk x k kf ka kd y t o) : In x.Rd y.nibp 196608 ∧ y.ring.fold.size = 1024 ∧ ∀ i < 196608, x.m0.dmem.get? (y.nibp + BitVec.ofNat 64 i) = some ((nibbleTables y.ring.fold).getD i 0) := by
  obtain ⟨nL, hS⟩ := T.sh
  have hz := hS.ring.1
  have hm : (y.nibp, nibbleTables y.ring.fold) ∈ y.regs := List.mem_append_left _ (List.mem_append_left _ (by simp))
  have hl : (nibbleTables y.ring.fold).length = 196608 := by rw [tab_length, hz]
  have := regIn T.inm T.rd hm (by rw [hl]; decide)
  rw [hl] at this
  refine ⟨this, hz, fun i hi ↦ ?_⟩
  rw [(T.inm.regs _ hm).2 i (by rw [hl]; exact hi), List.getD_eq_getElem]

theorem Tk.colIn (T : Tk x k kf ka kd y t o) {J kk : Nat} (hJ : J < 128) (hk : kk < 3) : In x.Rd (y.nibp + BitVec.ofNat 64 (1536 * J + 512 * kk)) 512 := T.nibIn.1.part (by omega) (by decide)

omit [Host] in
theorem acc_regs (kk : Nat) : (c3750 kk).vregs = nibV :: accV accG ∧ (c3807 kk).vregs = nibV :: accV accG ∧ (c3857 kk).vregs = nibV :: accV accG ∧ (c3914 kk).vregs = nibV :: accV accG := ⟨rfl, rfl, rfl, rfl⟩

/-- The cut `c3750`, with the column's place. -/
@[expose] def AtL (x : Fx) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (s h : Nat) (P : Projection) (kk J : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  AtC x y t o b s h P kk 0 J g d ∧ g 148 = y.nibp + BitVec.ofNat 64 (1536 * J + 512 * kk + 480)
/-- The cut `c3857`, with the column's offset. -/
@[expose] def AtU (x : Fx) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (s h : Nat) (P : Projection) (kk J : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  AtC x y t o b s h P kk 32 J g d ∧ g 144 = BitVec.ofNat 64 (1536 * J)
/-- After the columns. -/
@[expose] def AtR (x : Fx) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (s h : Nat) (P : Projection) (kk hb : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (AtFo y t o b s h P g d ∧ Cols x (bk y t h) 128 d.dmem ∧ g 146 = y.nibp + BitVec.ofNat 64 (480 + 512 * kk) ∧ Rows x y.ring.fold (bk y t h) kk hb d.dmem) ∧
    Acc y.ring.fold (bk y t h) kk hb 128 fun i ↦ g (150 + i)

theorem good3750 (T : Tk x k kf ka kd y t o) {kk J : Nat} (hk : kk < 3) {B : Cut2} (hs : Walk.Shape { L0 with words := [] } [(149, 512)] [] [] B)
    (ha : B.aliases = [(.var 148, 33, 480)] ++ jobA) : Good x k B (five y t b) (AtL x y t o b s h P kk J) := T.good hs ha fun g d _ H ↦
  ⟨H.1.fo.rg.gh, by intro q hq; obtain rfl := List.mem_singleton.mp hq; show In _ (g 149) 512; rw [H.1.v149]; exact T.colIn H.1.hJ hk, by simp, List.Pairwise.nil, by
    intro q hq; obtain rfl := List.mem_singleton.mp hq; refine ⟨(149, 512), rfl, by decide, ?_⟩
    show g 148 = g 149 + BitVec.ofNat 64 480
    rw [H.2, H.1.v149, shift_add]⟩

theorem good3857 (T : Tk x k kf ka kd y t o) {kk J : Nat} (hk : kk < 3) {B : Cut2} (hs : Walk.Shape { L0 with words := [] } [(149, 512)] [] [] B)
    (ha : B.aliases = [(.bin .add .W64 (.var 146) (.var 144), 33, 480)] ++ jobA) : Good x k B (five y t b) (AtU x y t o b s h P kk J) := T.good hs ha fun g d _ H ↦
  ⟨H.1.fo.rg.gh, by intro q hq; obtain rfl := List.mem_singleton.mp hq; show In _ (g 149) 512; rw [H.1.v149]; exact T.colIn H.1.hJ hk, by simp, List.Pairwise.nil, by
    intro q hq; obtain rfl := List.mem_singleton.mp hq; refine ⟨(149, 512), rfl, by decide, ?_⟩
    show BinOp.apply .add .W64 (g 146) (g 144) = g 149 + BitVec.ofNat 64 480
    rw [add64, H.2, H.1.v146, H.1.v149, shift_add, shift_add]; congr 2; omega⟩

omit [Host] in
theorem acc_mem : ∀ p ∈ accV accG, ∃ r < 8, p = (regsA.getD r .mm0, (List.range 4).map (accG r)) := by decide +kernel

/-- **The accumulators' ghosts** of a cut, from the lanes that a walk left. -/
theorem set_acc {B : Cut2} {F : (Nat → BitVec 64) → MachineData → Prop} {v : Nat → BitVec 64} (H : HAt x k (noAcc B) (five y t b) F g st)
    (hB : B.vregs = nibV :: accV accG) (hf : ∀ i < 32, stFree (some (150 + i)) (noAcc B).S = true ∧ (noAcc B).rs.all (fun p ↦ p.1 != 150 + i) = true)
    (hv : ∀ r < 8, ∀ j < 8, lane64 (st.data.zmms.get512 (regsA.getD r .mm0)) j = if j < 4 then v (4 * r + j) else 0) :
    ∃ g', HAt x k B (five y t b) (fun _ _ ↦ True) g' st ∧ (∀ j, ¬ (150 ≤ j ∧ j < 182) → g' j = g j) ∧ ∀ i < 32, g' (150 + i) = v i := by
  obtain ⟨g', h1, h2⟩ := HAt.setL (fun j ↦ v (j - 150)) (l := List.range' 150 32) (H.imp (P' := fun _ _ ↦ True) fun _ ↦ trivial) fun j hj ↦ by
    have hj := List.mem_range'_1.mp hj
    have := hf (j - 150) (by omega)
    rw [show 150 + (j - 150) = j by omega] at this
    exact ⟨by omega, this⟩
  have g1 : ∀ i < 32, g' (150 + i) = v i := fun i hi ↦ by
    rw [h2, ite_eq_left (List.mem_range'_1.mpr (by omega)), Nat.add_sub_cancel_left]
  refine ⟨g', h1.addV rfl fun p hp ↦ ?_, fun j hj ↦ by rw [h2, ite_eq_right fun h ↦ hj (by have := List.mem_range'_1.mp h; omega)], g1⟩
  rw [hB] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h1.at2.m.vregs _ _ rfl
  · obtain ⟨r, hr, rfl⟩ := acc_mem p hp
    intro j hj
    have hj : 64 * j < 512 := hj
    rw [hv r hr j (by omega)]
    by_cases h4 : j < 4
    · rw [ite_eq_left h4, vlaneAt, List.getD_eq_getElem _ _ (by simpa using h4), List.getElem_map, List.getElem_range]
      show _ = g' (150 + 4 * r + j)
      rw [Nat.add_assoc, g1 _ (by omega)]
    · rw [ite_eq_right h4, vlaneAt, List.getD_eq_default _ _ (by simp; omega)]; rfl

/-- **The lanes of the accumulators** after a walk whose state is `accOk`. -/
theorem acc_lanes {E : Env} {S : SState} {m : MachineData} (hm : Match E S m) {o : Nat} (ha : accOk o S = true) :
    ∀ r < 8, ∀ j < 8, lane64 (m.zmms.get512 (regsA.getD r .mm0)) j = if j < 4 then (accS o ((4 * r + j) / 4) ((4 * r + j) % 4)).eval E else 0 := by
  intro r hr j hj
  simp only [accOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range] at ha
  obtain ⟨h1, h2⟩ := ha
  have hl := h1 (regsA.getD r .mm0) (by rw [List.getD_eq_getElem _ _ (by exact hr)]; exact List.getElem_mem _)
  cases hv : S.vreg (regsA.getD r .mm0) with
  | none => rw [hv] at hl; cases hl
  | some ls =>
    rw [hv] at hl
    rw [hm.vregs _ _ hv j (by show 64 * j < 512; omega)]
    by_cases h4 : j < 4
    · rw [ite_eq_left h4, ← h2 (4 * r + j) (by omega), lnF, show (4 * r + j) / 4 = r by omega, show (4 * r + j) % 4 = j by omega, hv]; rfl
    · have hl : ls.length = 4 := hl
      rw [ite_eq_right h4, vlaneAt, List.getD_eq_default _ _ (by omega)]; rfl

/-- **The facts of a turn.** -/
theorem AtC.turn (T : Tk x k kf ka kd y t o) {A : Cut2} {F : (Nat → BitVec 64) → MachineData → Prop} {kk hb J : Nat} (H : HAt x k A (five y t b) F g st) (C : AtC x y t o b s h P kk hb J g st.data) (hk : kk < 3)
    (hhb : hb ≤ 32) (h33 : A.rs[33]? = some (149, 512)) : Acc y.ring.fold (bk y t h) kk hb (J + 1) fun i ↦ (accS (3744 + hb) (i / 4) (i % 4)).eval (A.envAt k g st.data) := by
  obtain ⟨n1, n2, n3⟩ := T.nibIn
  have hJ := C.hJ
  refine acc_step (env := A.envAt k g st.data) n2 hJ hk (fun i hi ↦ ?_) C.v143 hhb (fun r hr ↦ ?_) C.acc
  · rw [rs_base h33]
    show st.data.dmem.get? (g 149 + _) = _
    have hin := (T.colIn hJ hk).2.2 i hi
    rw [C.v149, H.hp.read T.ok hin, shift_add, n3 _ (by omega)]
  · rw [rs_base H.regs.fr, show g (17, x.F + 8).1 = x.fb from H.fbase]
    exact C.cols J hJ r hr

/-- A turn keeps the rest. -/
theorem AtC.keep (T : Tk x k kf ka kd y t o) {A : Cut2} {F : (Nat → BitVec 64) → MachineData → Prop} {kk hb J : Nat} {g' : Nat → BitVec 64} (H : HAt x k A (five y t b) F g st) (C : AtC x y t o b s h P kk hb J g st.data)
    (hhb : hb ≤ 32) (hk : kk < 3) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) (hw : writesWithin S [] = true) (hs : Same x (five y t b) st.data.dmem st1.data.dmem (InLim (A.envAt k g st.data) []))
    (hg : ∀ j, j < 93 ∨ j ∈ keepF ∨ j = 146 → g' j = g j) : AtFo y t o b s h P g' st1.data ∧ Cols x (bk y t h) 128 st1.data.dmem ∧ g' 146 = y.nibp + BitVec.ofNat 64 (480 + 512 * kk) ∧
      Rows x y.ring.fold (bk y t h) kk hb st1.data.dmem := by
  have fr : ∀ i < 11992, st1.data.dmem.get? (x.fb + BitVec.ofNat 64 i) = st.data.dmem.get? (x.fb + BitVec.ofNat 64 i) := fun i hi ↦ H.frameB T.ok hm hw (by rw [T.F]; exact hi) fun q hq ↦ by cases hq
  exact ⟨C.fo.to (fun j hj ↦ hg j (hj.imp_right .inl)) (C.fo.rg.pj.same hs fun q hq ↦ absurd hq lim_none), C.cols.same (by decide) fun i _ _ ↦ fr i (by omega), (hg 146 (.inr (.inr rfl))).trans C.v146,
    C.rows.same (.inl (by omega)) (by omega) fun i _ _ ↦ fr i (by omega)⟩

theorem f3750_keep {E : Env} : (∀ j, j < 93 ∨ j ∈ keepF ∨ j = 146 → gOf f3750 E j = E.vars j) ∧ ∀ j, j < 93 ∨ j ∈ keepF ∨ j = 146 → gOf f3857 E j = E.vars j := by
  constructor <;>
  · intro j hj
    refine gOf_out fun p hp e ↦ ?_
    simp only [f3750, f3857, inc, List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [keepF, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hp with rfl | rfl | rfl <;> simp only at e <;> omega

theorem bound143 {J : Nat} (hJ : J < 128) {E : Env} (h : E.vars 143 = BitVec.ofNat 64 (64 * J)) : ∀ q ∈ nibB, (q.1.eval E).toNat < q.2 := fun q hq ↦ by
  obtain rfl := List.mem_singleton.mp hq
  show (E.vars 143).toNat < 8129
  rw [h, toNat_ofNat_of (by omega)]; omega

omit [Host] in
theorem shape_na (kk : Nat) : Walk.Shape { L0 with words := [] } [(149, 512)] [] [] (noAcc (c3750 kk)) ∧ Walk.Shape { L0 with words := [] } [(149, 512)] [] [] (noAcc (c3857 kk)) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- What a cut of the columns has without the accumulators. -/
@[expose] def PreL (x : Fx) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (s h : Nat) (P : Projection) (kk hb J : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (AtFo y t o b s h P g d ∧ Cols x (bk y t h) 128 d.dmem ∧ g 146 = y.nibp + BitVec.ofNat 64 (480 + 512 * kk) ∧ Rows x y.ring.fold (bk y t h) kk hb d.dmem) ∧ J < 128 ∧
    g 143 = BitVec.ofNat 64 (64 * J) ∧ g 149 = y.nibp + BitVec.ofNat 64 (1536 * J + 512 * kk)

theorem goodN (T : Tk x k kf ka kd y t o) {kk J : Nat} (hk : kk < 3) : Good x k (noAcc (c3750 kk)) (five y t b) (fun g d ↦ PreL x y t o b s h P kk 0 J g d ∧ g 148 = y.nibp + BitVec.ofNat 64 (1536 * J + 512 * kk + 480)) ∧
    Good x k (noAcc (c3857 kk)) (five y t b) (fun g d ↦ PreL x y t o b s h P kk 32 J g d ∧ g 144 = BitVec.ofNat 64 (1536 * J)) := by
  constructor
  · refine T.good (shape_na kk).1 (al := [(.var 148, 33, 480)]) rfl fun g d _ H ↦ ⟨H.1.1.1.rg.gh, by intro q hq; obtain rfl := List.mem_singleton.mp hq; show In _ (g 149) 512; rw [H.1.2.2.2]; exact T.colIn H.1.2.1 hk,
      by simp, List.Pairwise.nil, ?_⟩
    intro q hq; obtain rfl := List.mem_singleton.mp hq; refine ⟨(149, 512), rfl, by decide, ?_⟩
    show g 148 = g 149 + BitVec.ofNat 64 480
    rw [H.2, H.1.2.2.2, shift_add]
  · refine T.good (shape_na kk).2 (al := [(.bin .add .W64 (.var 146) (.var 144), 33, 480)]) rfl fun g d _ H ↦ ⟨H.1.1.1.rg.gh, by intro q hq; obtain rfl := List.mem_singleton.mp hq; show In _ (g 149) 512; rw [H.1.2.2.2]; exact T.colIn H.1.2.1 hk,
      by simp, List.Pairwise.nil, ?_⟩
    intro q hq; obtain rfl := List.mem_singleton.mp hq; refine ⟨(149, 512), rfl, by decide, ?_⟩
    show BinOp.apply .add .W64 (g 146) (g 144) = g 149 + BitVec.ofNat 64 480
    rw [add64, H.2, H.1.1.2.2.1, H.1.2.2.2, shift_add, shift_add]; congr 2; omega

theorem goodR (T : Tk x k kf ka kd y t o) (kk : Nat) {F : (Nat → BitVec 64) → MachineData → Prop} (h : ∀ g d, F g d → Gh y t o b g) :
    Good x k (noAcc (c3807 kk)) (five y t b) F ∧ Good x k (noAcc (c3914 kk)) (five y t b) F := ⟨good0 T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl h, good0 T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl h⟩

omit [Host] in
/-- Free ghosts, one cut at a time. -/
theorem free_at {kk : Nat} (hk : kk < 3) {B : Cut2} (hB : B ∈ [noAcc (c3750 kk), noAcc (c3807 kk), noAcc (c3857 kk), noAcc (c3914 kk)]) : ∀ i < 32, stFree (some (150 + i)) B.S = true ∧ B.rs.all (fun p ↦ p.1 != 150 + i) = true := fun i hi ↦ by
  simpa only [Bool.and_eq_true] using List.all_eq_true.mp (free_acc kk hk i hi) B hB

omit [Host] in
theorem Acc.of {eL : Array E} {B : Array K} {kk hb J : Nat} {v v' : Nat → BitVec 64} (h : Acc eL B kk hb J v) (hv : ∀ i < 32, v' i = v i) : Acc eL B kk hb J v' := fun b hb w hw c hc e he ↦ by
  rw [hv _ (by omega)]; exact h b hb w hw c hc e he

omit [Host] in
theorem out_acc {g g' : Nat → BitVec 64} (h : ∀ j, ¬ (150 ≤ j ∧ j < 182) → g' j = g j) : ∀ j, j < 93 ∨ j ∈ keepF ∨ j = 146 → g' j = g j := fun j hj ↦ h j (by
  simp only [keepF, List.mem_cons, List.not_mem_nil, or_false] at hj; omega)

/-- **The pass over the columns for the rows below `32`.** -/
theorem cols_lo (T : Tk x k kf ka kd y t o) {kk : Nat} (hk : kk < 3) : ∀ r J (g : Nat → BitVec 64) (st : MachineState), J + r = 127 → HAt x k (c3750 kk) (five y t b) (AtL x y t o b s h P kk J) g st →
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k (c3807 kk) (five y t b) (AtR x y t o b s h P kk 0) g' st') st := by
  obtain ⟨S, hrun, e1, e2, ha, hw⟩ := g3750 kk hk
  intro r
  induction r with
  | zero =>
    intro J g st hr H
    have C := H.p.1
    have v143 := C.v143
    have hv : (g 143).toNat = 64 * J := by rw [v143, toNat_ofNat_of (by omega)]
    refine H.walkB T.ok T.pc (bound143 C.hJ v143) hrun ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have c := turn_eq hl.2.1.1 (by show 64 + (g 143).toNat < _; omega) (by decide)
      simp only [env_vars, hv, Bool.true_eq_false, eq_iff_iff, iff_false] at c; omega
    · have H2 : HAt x k (noAcc (c3807 kk)) (five y t b) (fun g' d ↦ AtFo y t o b s h P g' d ∧ Cols x (bk y t h) 128 d.dmem ∧ g' 146 = y.nibp + BitVec.ofNat 64 (480 + 512 * kk) ∧ Rows x y.ring.fold (bk y t h) kk 0 d.dmem) _ st' :=
        H.to T.ok (goodR T kk fun _ _ h ↦ h.1.rg.gh).1 T.F hl e2 fun hp' hs ↦ C.keep T H (by decide) hk hl.1 hw hs fun _ _ ↦ rfl
      obtain ⟨g', h1, h2, h3⟩ := set_acc (B := c3807 kk) (v := fun i ↦ (accS 3744 (i / 4) (i % 4)).eval ((c3750 kk).envAt k g st.data)) H2 (acc_regs kk).2.1 (free_at hk (by simp)) (acc_lanes hl.1 ha)
      have p := H2.p
      refine .done _ ⟨g', h1.imp fun _ ↦ ⟨⟨p.1.to (fun j hj ↦ out_acc h2 j (hj.imp_right .inl)) p.1.rg.pj, p.2.1, (out_acc h2 146 (.inr (.inr rfl))).trans p.2.2.1, p.2.2.2⟩, ?_⟩⟩
      have := C.turn T H hk (by decide) rfl
      rw [show J + 1 = 128 by omega] at this
      exact this.of h3
  | succ r ih =>
    intro J g st hr H
    have C := H.p.1
    have v143 := C.v143
    have hv : (g 143).toNat = 64 * J := by rw [v143, toNat_ofNat_of (by omega)]
    refine H.walkB T.ok T.pc (bound143 C.hJ v143) hrun ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have H2 : HAt x k (noAcc (c3750 kk)) (five y t b) (fun g d ↦ PreL x y t o b s h P kk 0 (J + 1) g d ∧ g 148 = y.nibp + BitVec.ofNat 64 (1536 * (J + 1) + 512 * kk + 480)) _ st' := H.to T.ok (goodN T hk).1 T.F hl e1 fun hp' hs ↦ ⟨⟨C.keep T H (by decide) hk hl.1 hw hs f3750_keep.1, by omega, by
          show BinOp.apply .add .W64 (g 143) (BitVec.ofNat 64 64) = _
          rw [add64, v143, ← BitVec.ofNat_add]; rfl, by
          show BinOp.apply .add .W64 (g 149) (BitVec.ofNat 64 1536) = _
          rw [add64, C.v149, shift_add, show 1536 * J + 512 * kk + 1536 = 1536 * (J + 1) + 512 * kk by omega]⟩, by
          show BinOp.apply .add .W64 (g 148) (BitVec.ofNat 64 1536) = _
          rw [add64, H.p.2, shift_add, show 1536 * J + 512 * kk + 480 + 1536 = 1536 * (J + 1) + 512 * kk + 480 by omega]⟩
      obtain ⟨g', h1, h2, h3⟩ := set_acc (B := c3750 kk) (v := fun i ↦ (accS 3744 (i / 4) (i % 4)).eval ((c3750 kk).envAt k g st.data)) H2 (acc_regs kk).1 (free_at hk (by simp)) (acc_lanes hl.1 ha)
      obtain ⟨⟨p, p1, p2, p3⟩, p4⟩ := H2.p
      refine ih (J + 1) g' st' (by omega) (h1.imp fun _ ↦ ⟨⟨p.1.to (fun j hj ↦ out_acc h2 j (hj.imp_right .inl)) p.1.rg.pj, p.2.1, (out_acc h2 146 (.inr (.inr rfl))).trans p.2.2.1, p.2.2.2, p1, (h2 143 (by decide)).trans p2,
        (h2 149 (by decide)).trans p3, ?_⟩, (h2 148 (by decide)).trans p4⟩)
      exact (C.turn T H hk (by decide) rfl).of h3
    · have c := turn_eq hl.2.1.1 (by show 64 + (g 143).toNat < _; omega) (by decide)
      simp only [env_vars, hv, eq_iff_iff, iff_true] at c; omega

/-- **The pass over the columns for the other rows.** -/
theorem cols_hi (T : Tk x k kf ka kd y t o) {kk : Nat} (hk : kk < 3) : ∀ r J (g : Nat → BitVec 64) (st : MachineState), J + r = 127 → HAt x k (c3857 kk) (five y t b) (AtU x y t o b s h P kk J) g st →
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k (c3914 kk) (five y t b) (AtR x y t o b s h P kk 32) g' st') st := by
  obtain ⟨S, hrun, e1, e2, ha, hw⟩ := g3857 kk hk
  intro r
  induction r with
  | zero =>
    intro J g st hr H
    have C := H.p.1
    have hv : (g 144).toNat = 1536 * J := by rw [H.p.2, toNat_ofNat_of (by omega)]
    refine H.walkB T.ok T.pc (bound143 C.hJ C.v143) hrun ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have c := turn_eq hl.2.1.1 (by show 1536 + (g 144).toNat < _; omega) (by decide)
      simp only [env_vars, hv, Bool.true_eq_false, eq_iff_iff, iff_false] at c; omega
    · have H2 : HAt x k (noAcc (c3914 kk)) (five y t b) (fun g' d ↦ AtFo y t o b s h P g' d ∧ Cols x (bk y t h) 128 d.dmem ∧ g' 146 = y.nibp + BitVec.ofNat 64 (480 + 512 * kk) ∧ Rows x y.ring.fold (bk y t h) kk 32 d.dmem) _ st' :=
        H.to T.ok (goodR T kk fun _ _ h ↦ h.1.rg.gh).2 T.F hl e2 fun hp' hs ↦ C.keep T H (by decide) hk hl.1 hw hs fun _ _ ↦ rfl
      obtain ⟨g', h1, h2, h3⟩ := set_acc (B := c3914 kk) (v := fun i ↦ (accS 3776 (i / 4) (i % 4)).eval ((c3857 kk).envAt k g st.data)) H2 (acc_regs kk).2.2.2 (free_at hk (by simp)) (acc_lanes hl.1 ha)
      have p := H2.p
      refine .done _ ⟨g', h1.imp fun _ ↦ ⟨⟨p.1.to (fun j hj ↦ out_acc h2 j (hj.imp_right .inl)) p.1.rg.pj, p.2.1, (out_acc h2 146 (.inr (.inr rfl))).trans p.2.2.1, p.2.2.2⟩, ?_⟩⟩
      have := C.turn T H hk (by decide) rfl
      rw [show J + 1 = 128 by omega] at this
      exact this.of h3
  | succ r ih =>
    intro J g st hr H
    have C := H.p.1
    have hv : (g 144).toNat = 1536 * J := by rw [H.p.2, toNat_ofNat_of (by omega)]
    refine H.walkB T.ok T.pc (bound143 C.hJ C.v143) hrun ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have H2 : HAt x k (noAcc (c3857 kk)) (five y t b) (fun g d ↦ PreL x y t o b s h P kk 32 (J + 1) g d ∧ g 144 = BitVec.ofNat 64 (1536 * (J + 1))) _ st' := H.to T.ok (goodN T hk).2 T.F hl e1 fun hp' hs ↦ ⟨⟨C.keep T H (by decide) hk hl.1 hw hs f3750_keep.2, by omega, by
          show BinOp.apply .add .W64 (g 143) (BitVec.ofNat 64 64) = _
          rw [add64, C.v143, ← BitVec.ofNat_add]; rfl, by
          show BinOp.apply .add .W64 (g 149) (BitVec.ofNat 64 1536) = _
          rw [add64, C.v149, shift_add, show 1536 * J + 512 * kk + 1536 = 1536 * (J + 1) + 512 * kk by omega]⟩, by
          show BinOp.apply .add .W64 (g 144) (BitVec.ofNat 64 1536) = _
          rw [add64, H.p.2, ← BitVec.ofNat_add]; rfl⟩
      obtain ⟨g', h1, h2, h3⟩ := set_acc (B := c3857 kk) (v := fun i ↦ (accS 3776 (i / 4) (i % 4)).eval ((c3857 kk).envAt k g st.data)) H2 (acc_regs kk).2.2.1 (free_at hk (by simp)) (acc_lanes hl.1 ha)
      obtain ⟨⟨p, p1, p2, p3⟩, p4⟩ := H2.p
      refine ih (J + 1) g' st' (by omega) (h1.imp fun _ ↦ ⟨⟨p.1.to (fun j hj ↦ out_acc h2 j (hj.imp_right .inl)) p.1.rg.pj, p.2.1, (out_acc h2 146 (.inr (.inr rfl))).trans p.2.2.1, p.2.2.2, p1, (h2 143 (by decide)).trans p2,
        (h2 149 (by decide)).trans p3, ?_⟩, (h2 144 (by decide)).trans p4⟩)
      exact (C.turn T H hk (by decide) rfl).of h3
    · have c := turn_eq hl.2.1.1 (by show 1536 + (g 144).toNat < _; omega) (by decide)
      simp only [env_vars, hv, eq_iff_iff, iff_true] at c; omega

end

end ProverX64V3Clmul.Whir.Project.Body
