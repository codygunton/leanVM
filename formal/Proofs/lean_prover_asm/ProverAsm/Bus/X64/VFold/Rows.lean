module

public import ProverAsm.Bus.X64.VFold.N9

/-!
# `vertical::fold`'s task: an input group of rows

`Vertical.load` transposes sixty-four rows: vector `j` lane `p` is row `8 p + j`. The code reads
the rows' limbs one by one (24 bytes a row) into the group's blocks at 1664, then copies the group
to 5632 (`memcpy`). `rowOff q` is where block word `q` (block `q / 12`, register `q % 12 / 4`,
qword `q % 4`) comes from; `groupOf_rows` is the transpose; `rows_g2` the leaf to `g2` from a cut
whose walk wrote the rows' limbs at 1664 (`rowsW`).
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto (limbW)

set_option Elab.async false

@[expose] public section

/-- The row block word `q` holds: block `v = q / 12`'s lane `4 (v % 2) + q % 4` of vector `v / 2`. -/
def rowE (q : Nat) : Nat := 8 * (4 * (q / 12 % 2) + q % 4) + q / 12 / 2

/-- Where block word `q` comes from: its row's limb `q % 12 / 4`. -/
def rowOff (q : Nat) : Nat := 24 * rowE q + 8 * (q % 12 / 4)

/-- The walk's writes at 1664: block word `q` the eight bytes of region `r` at `o + rowOff q`. -/
def rowsW (r o : Nat) (Sy : SState) : Bool :=
  (List.range 192).all fun q => (List.range 8).all fun t =>
    findWrite 8 (1664 + (8 * q + t)) Sy.mem == some (.load r (o + rowOff q) 8, t)

/-- An element is the lane of its limbs. -/
theorem laneOf_limbW (f : Fin 4 → E) (j : Fin 4) : laneOf (fun k j => limbW (f j) k) j = f j := by
  have e : ∀ x : E, E.ofLimbs (K.ofBitVec (x.limb 0).lane.toBitVec) (K.ofBitVec (x.limb 1).lane.toBitVec)
      (K.ofBitVec (x.limb 2).lane.toBitVec) = x := fun ⟨a, b, c⟩ => by
    simp only [E.limb]
    rfl
  exact e (f j)

/-- **Sixty-four rows transposed**: the group whose block `v`'s word `(k, j)` is limb `k` of row
`8 (4 (v % 2) + j) + v / 2` is `loadRuns` of the rows. -/
theorem groupOf_rows (src : Nat → E) :
    groupOf (fun v k j => limbW (src (8 * (4 * (v.val % 2) + j.val) + v.val / 2)) k) =
      Vertical.loadRuns src := by
  funext jv p
  unfold groupOf
  rw [laneOf_limbW (fun j => src (8 * (4 * ((2 * jv.val + p.val / 4) % 2) + j.val) + (2 * jv.val + p.val / 4) / 2))]
  unfold Vertical.loadRuns
  congr 1
  simp only
  omega

/-- Block word `q`'s row and limb. -/
theorem rowE_of (v : Fin 16) (k : Fin 3) (j : Fin 4) :
    rowE (12 * v.val + 4 * k.val + j.val) = 8 * (4 * (v.val % 2) + j.val) + v.val / 2 ∧
      (12 * v.val + 4 * k.val + j.val) % 12 / 4 = k.val := by
  unfold rowE
  omega

theorem rowsW_get {r o : Nat} {Sy : SState} (h : rowsW r o Sy = true) {q t : Nat} (hq : q < 192) (ht : t < 8) :
    findWrite 8 (1664 + (8 * q + t)) Sy.mem = some (.load r (o + rowOff q) 8, t) := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_range.mpr hq)) t (List.mem_range.mpr ht)
  exact beq_iff_eq.mp this

section
variable [Host] {R : LaneReps} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-- **The rows' group copied** to 5632 from a cut `A` whose walk wrote the rows' limbs at 1664
(`rowsW`, region `rr` from `o`, its row `e`'s limb `c` limb `c` of `xs e`): at `g2`, input group
`2 g` the rows' `loadRuns`. -/
theorem rows_g2 (hpre : VFoldPre lanes S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {Sm : Nat}
    (hcpy : MemcpySpec Sm) (hSm : Sm + 8888 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hAc : A.rs.take 10 = baseRs) (hAb : A.born = [8, 9])
    (hAl : A.S.labels.lookup ".LCPI400_1" = some 6) (hA14 : A.rs[14]? = some (29, 40)) {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) A P g st)
    (hP : Ph S inputs dst i m0 g st.data) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st' (.call "memcpy" g2.i))
    (hrdi : Sy.reg .rdi = some (.ptr 8 5632)) (hrdx : Sy.reg .rdx = some (.lit 1536))
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) (hrsi : Sy.reg .rsi = some (.ptr 8 1664))
    {σ : List (Nat × Sym)} (hσ : ∀ j < 400, j ≠ 47 → j ≠ 37 → j ≠ 46 → σ.lookup j = none)
    (h47 : (sv σ 47).eval (A.envAt k g st.data) = BitVec.ofNat 64 (2 * (g 31).toNat))
    (h37 : (sv σ 37).eval (A.envAt k g st.data) = ibuf m0 (task inputs i).1)
    (h46 : (sv σ 46).eval (A.envAt k g st.data) = BitVec.ofNat 64 (tOnes inputs i).length)
    (hok : callOk2 σ [] (resS 5632 400) A g2 15 Sy dirtyC [(8, 5632, 5632 + 1536)] [] = true)
    (hcv : (A.dirty ++ dirtyB ++ [(8, 5632, 5632 + 1536)]).all (covered σ (exOf [] (resS 5632 400)) A g2) = true)
    {rr o : Nat} (hw : rowsW rr o Sy = true) {src : Nat → E}
    (hsrc : ∀ e < 64, ∀ c (hc : c < 3), (A.envAt k g st.data).load rr (o + (24 * e + 8 * c)) 8 = limbW (src e) ⟨c, hc⟩)
    (hget : (vIn inputs (task inputs i).1).get (2 * (g 31).toNat) = Vertical.loadRuns src) :
    Eventually (step1 Host.exe) (fun st2 => AtC k S inputs dst i m0 g2 Pg2 st2) st' := by
  obtain ⟨-, h31, h21, h17, h5, h30, -, hk, -⟩ := stage_ctx hpre hS hAc hAl hA14 hA hP
  let env := A.envAt k g st.data
  have hsf := stack_facts hpre
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hP.loc
  obtain ⟨-, -, h8, h9⟩ := regions_base (k := k) hAc g st.data
  have e5632 : (g 23 + BitVec.ofNat 64 5632).toNat = (g 23).toNat + 5632 := toNat_add_ofNat _ _ (by omega)
  have e1664 : (g 23 + BitVec.ofNat 64 1664).toNat = (g 23).toNat + 1664 := toNat_add_ofNat _ _ (by omega)
  -- the walk's bytes at 1664: the rows' limbs
  have hrow : ∀ q < 192, ∀ t < 8, st'.data.dmem.get? (g 23 + BitVec.ofNat 64 (1664 + (8 * q + t))) =
      some (Sym.byteOf (limbW (src (rowE q)) ⟨q % 12 / 4, by omega⟩) t) := fun q hq t ht => by
    rw [hm.mem 8 (g 23) 8768 h8 _ (by omega)]
    unfold memByte
    rw [rowsW_get hw hq ht]
    show some (Sym.byteOf (env.load rr (o + rowOff q) 8) t) = _
    rw [rowOff, hsrc _ (by unfold rowE; omega) _ (by omega)]
  refine Eventually.mono (copy_call hpre hS hcpy hSm (A := A) (B := g2) hAc hAb hA hP.toBase hm hpc
    (o := 5632) (n := 1536) (N := 1536) (by decide) le_rfl
    (by rw [show reg st'.data .rdi = _ from hm.regs .rdi _ hrdi]
        show env.base 8 + BitVec.ofInt 64 5632 = _
        rw [Env.base_eq h8]; rfl)
    (by rw [show reg st'.data .rdx = _ from hm.regs .rdx _ hrdx]; rfl)
    (by rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp,
          alias_ret (k := k) (c := A) hAc hP.ret st.data, Env.base_eq h9, hP.ret,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (src := g 23 + BitVec.ofNat 64 1664)
    (by rw [show reg st'.data .rsi = _ from hm.regs .rsi _ hrsi]
        show env.base 8 + BitVec.ofInt 64 1664 = _
        rw [Env.base_eq h8]; rfl)
    (fun j hj => by
      rw [addr_add, show 1664 + j = 1664 + (8 * (j / 8) + j % 8) by omega,
        hrow _ (by omega) _ (Nat.mod_lt _ (by decide))]
      rfl)
    (by unfold NoWrap; rw [e1664]; omega)
    (by unfold Apart; rw [e5632, e1664]; omega)
    (σ := σ) (res := []) (resM := resS 5632 400) (p := 15) hok hcv
    fun st2 hM2 hdf2 hcp _ => ?_) fun st2 h => ⟨_, h⟩
  let G := gC σ [] (resS 5632 400) env st2.data
  have hkeep : ∀ j < 37, G j = g j := fun j hj => by
    show gC _ _ _ _ _ _ = _
    rw [gC_low (by omega)]
    exact sv_keep (hσ j (by omega) (by omega) (by omega) (by omega))
  have h99 : G 99 = g 99 := by
    show gC _ _ _ _ _ _ = _
    rw [gC_low (by omega)]
    exact sv_keep (hσ 99 (by omega) (by omega) (by omega) (by omega))
  have hPh := hP.keep hM2 hdf2 hkeep h99
  have h31' : G 31 = g 31 := hkeep 31 (by decide)
  refine ⟨fresh2_none (by decide), ?_,
    bounds_loop hpre (c := g2) (k := k) (G := G) (d := st2.data) rfl rfl hPh.loc
      (by rw [hkeep 21 (by decide)]; exact h21)
      (by rw [Env.base_eq (show (g2.envAt k G st2.data).regions[11]? = some (G 26, 192) from rfl)]; exact hPh.chal)
      (by rw [hkeep 30 (by decide)]; exact h30),
    { toPh := hPh, rb := ?_, rc := ?_, g47 := ?_, st := ?_ }⟩
  · intro q hq
    simp only [g2, mk, List.mem_singleton] at hq
    subst hq
    exact alias_ret (k := k) (c := g2) rfl hPh.ret st2.data
  · show gC _ _ _ _ _ _ = _
    rw [gC_low (by omega)]
    exact h37
  · show gC _ _ _ _ _ _ = _
    rw [gC_low (by omega)]
    exact h46
  · show gC _ _ _ _ _ _ = BitVec.ofNat 64 (2 * (G 31).toNat)
    rw [gC_low (by omega), h31']
    exact h47
  · show _ = (vIn inputs (task inputs i).1).get (2 * (G 31).toNat)
    rw [h31', hget, ← groupOf_rows]
    refine congrArg groupOf (funext fun v => funext fun c => funext fun j => ?_)
    have hq : 12 * v.val + 4 * c.val + j.val < 192 := by omega
    obtain ⟨he, hc⟩ := rowE_of v c j
    show gC _ _ _ _ _ _ = _
    rw [gC_res hq, Env.base_eq h8]
    refine word_of_bytes fun t ht => ?_
    rw [addr_add, show 5632 + 8 * (12 * v.val + 4 * c.val + j.val) + t =
      5632 + (8 * (12 * v.val + 4 * c.val + j.val) + t) by omega, hcp _ (by omega), addr_add,
      hrow _ hq _ ht]
    have hc' : (⟨(12 * v.val + 4 * c.val + j.val) % 12 / 4, by omega⟩ : Fin 3) = c := Fin.ext hc
    rw [hc', he]

end

end

end ProverAsm.Bus.X64.VFold
