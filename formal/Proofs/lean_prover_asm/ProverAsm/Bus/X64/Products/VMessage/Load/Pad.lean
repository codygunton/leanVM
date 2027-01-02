module

public import ProverAsm.Bus.X64.Products.VMessage.Load.PadWalks
public import ProverAsm.Bus.X64.Products.VMessage.Load.StepsState
public import ProverAsm.Bus.X64.Products.VMessage.Call
public meta import ProverAsm.Bus.X64.Products.VMessage.Load.PadWalks
public meta import ProverAsm.Bus.X64.Products.VMessage.Load.StepsState

/-!
# `vertical::message`'s task: the group past the table, padded

`g_step`: from `gp`, the padding (`F192::ONE`, `pad_eval`), then `memcpy` of the group's rows that
the table has (`MemcpySpec`) to `pc`, the local area's copy the group padded (`PadAt`); the panic
`slice_index_fail` never (the group has at most 63 rows). `c_step`: the slots loaded from the copy to
the block's test.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.ProductsInto (badd bsub bmul bshl bult)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- The local area's copy of group `j` from 4104: row `e`'s limb `c`, the rows past the table
`F192::ONE`. -/
def PadAt (values : Array E) (j : Nat) (d : DataMem) (b : BitVec 64) : Prop :=
  ∀ e < 64, ∀ c < 3, ∀ t < 8, d.get? (b + BitVec.ofNat 64 (4104 + (24 * e + (8 * c + t)))) =
    some (Sym.byteOf (lwk c (values.getD (64 * j + e) 1)) t)

end

public section

theorem slotsLookup_pad : slotsLookup 6 4104 = true := by decide +kernel

theorem one_limbs : lwk 0 (1 : E) = BitVec.ofNat 64 1 ∧ lwk 1 (1 : E) = 0#64 ∧ lwk 2 (1 : E) = 0#64 := by
  have h1 : (1 : E) = E.ofLimbs (K.ofBitVec 1#64) (K.ofBitVec 0#64) (K.ofBitVec 0#64) := by
    rw [E.one_def]; rfl
  rw [h1]
  exact ⟨rfl, rfl, rfl⟩

/-- `F192::ONE`'s first two words' bytes. -/
theorem one_bytes : ∀ w < 2, ∀ t < 8,
    (wordsLE [1, 0, 0])[8 * w + t]? = some (Sym.byteOf (BitVec.ofNat 64 (if w = 0 then 1 else 0)) t) := by
  decide +kernel

theorem shl3 {a : Nat} (h : 8 * a < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * a) := by
  rw [bshl _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_of (by omega), toNat_of h,
    show a * 2 ^ 3 = 8 * a by ring, Nat.mod_eq_of_lt h]

section
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S [(reg m0 .rdi, 96)] m0)]

/-- A byte of a label region is not one the task may change. -/
theorem lab_not_wr (hpre : VMessagePre rt S values ones eq task inp m0) {x : BitVec 64 × Nat}
    (hx : x ∈ labRs) {i : Nat} (hi : i < x.2) : ¬Wr S m0 (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, -, hap, hout⟩ := labs_ok hpre x hx
  have hst := TaskPre.stack hpre.1
  unfold NoWrap at hnw
  have e : (x.1 + BitVec.ofNat 64 i).toNat = x.1.toNat + i := toNat_add_ofNat _ _ (by omega)
  rintro (h | ⟨q, hq, hin⟩)
  · rw [scratch_iff hpre] at h
    unfold Apart at hap
    rw [TaskPre.rsp_sub_toNat hpre.1 le_rfl] at hap
    omega
  · have hq' := hout q hq
    have hqn := (hpre.1.2.2.2.2.2.2.1 q hq).2.1
    unfold NoWrap at hqn
    rw [inRange_iff hqn] at hin
    unfold Apart at hq'
    omega

/-- **The padding's words**: `F192::ONE`'s limbs, the constant's words read while `Bs` holds. -/
theorem pad_eval (hpre : VMessagePre rt S values ones eq task inp m0) {g : Nat → BitVec 64}
    {d : MachineData} (hB : Bs S m0 g d) {env : Env} (h0 : env.mem0 = d.dmem) (hb5 : env.base 5 = g 20)
    {c : Nat} (hc : c < 3) : (padS c).eval env = lwk c (1 : E) := by
  obtain ⟨o0, o1, o2⟩ := one_limbs
  have hx : ((Kraken.label! oneLabel).toBitVec, (wordsLE [1, 0, 0]).length) ∈ labRs :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(oneLabel, wordsLE [1, 0, 0]), by simp [consts], rfl⟩)
  obtain ⟨htab, -⟩ := hpre.1.2.2.2.1
  have hby := (htab (oneLabel, wordsLE [1, 0, 0]) (consts_ok _ (by simp [consts])).1).1.1
  have hlen : (wordsLE [1, 0, 0]).length = 24 := by decide
  have L : ∀ w < 2, env.load 5 (8 * w) 8 = BitVec.ofNat 64 (if w = 0 then 1 else 0) := fun w hw => by
    apply ProverAsm.Bus.X64.ProductsInto.Kernel.load_of_byteOf
    intro t ht
    have hl : 8 * w + t < (wordsLE [1, 0, 0]).length := by rw [hlen]; omega
    rw [hb5, h0, hB.one, hB.mem _ (lab_not_wr hpre hx hl), hby _ hl, ← List.getElem?_eq_getElem hl]
    exact one_bytes w hw t ht
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · show env.load 5 (8 * 0) 8 = _
    rw [L 0 (by decide), o0]
    rfl
  · show env.load 5 (8 * 1) 8 = _
    rw [L 1 (by decide), o1]
    rfl
  · show BitVec.ofNat 64 0 = _
    rw [o2]

/-- **The group past the table**: padded, its rows in the table copied, to `pc`. -/
theorem g_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 5816 ≤ S) {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) gp
      (fun g d => LP S values ones eq task m0 j j g d ∧ ((g 46).toNat = 64 * j ∧ values.size < 64 * j + 64 ∧
        Vertical.covered ones (16 * j) (16 * j + 16) = false)) g st) :
    Eventually C.tr (fun st =>
      ∃ g', At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) pc
        (fun g d => LP S values ones eq task m0 j j g d ∧
          (PadAt values j d.dmem (g 21) ∧ Vertical.covered ones (16 * j) (16 * j + 16) = false)) g' st) st := by
  obtain ⟨⟨⟨hB, hQ⟩, ⟨h22, h21, h19⟩, hI⟩, h46, hsz, hnc⟩ := hA.p
  have hjl := hQ.grp_lt hpre.2.2.2.1
  have hv := hpre.2.2.2.1
  have hjs : 64 * j < values.size := by
    have := hQ.hi
    have : lastG values task ≤ (values.size + 63) / 64 := Nat.min_le_right _ _
    omega
  have hst := TaskPre.stack hpre.1
  have hlt := locTop_le hpre hS
  have t21 := hB.loc
  let env := gp.envAt k g st.data
  have h6 : env.regions[6]? = some (g 21, 5696) := rfl
  have h26 : g 26 = BitVec.ofNat 64 values.size := by rw [ofNat_toNat64 (g 26), hQ.e26]
  have h46' : g 46 = BitVec.ofNat 64 (64 * j) := by rw [ofNat_toNat64 (g 46), h46]
  have eMin : minS.eval env = BitVec.ofNat 64 (64 * j) := by
    show (if CmpOp.apply .ult .W64 (g 26) (g 46) = true then g 26 else g 46) = _
    rw [h26, h46', bult, toNat_of (by omega), toNat_of (by omega)]
    simp only [show ¬values.size < 64 * j by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  have eSub : BinOp.apply .sub .W64 (g 26) (minS.eval env) = BitVec.ofNat 64 (values.size - 64 * j) := by
    rw [eMin, h26]
    exact subn (by omega) (by omega)
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.1.1) (cuts := gcuts ++ [2245]) (jt := jt) wG ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the panic: never
    exfalso
    have c := hc.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (g 26) (minS.eval env)) (BitVec.ofNat 64 65)) = true at c
    rw [eSub, bult, toNat_of (by omega), toNat_of (by decide)] at c
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at c
    omega
  · -- `memcpy`
    obtain ⟨r1, r2, r3, r4⟩ := wG1_regs
    have eLen : lenS.eval env = BitVec.ofNat 64 (24 * (values.size - 64 * j)) := by
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (g 26) (minS.eval env))
        (BitVec.ofNat 64 3)) (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (g 26)
          (minS.eval env)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) = _
      rw [eSub, shl3 (by omega), bmul, badd, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
      congr 1
      ring
    have eSrc : srcS.eval env = envW m0 4 + BitVec.ofNat 64 (1536 * j) := by
      show BinOp.apply .add .W64 (g 27) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (minS.eval env)
        (BinOp.apply .mul .W64 (minS.eval env) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      simp only [badd, bmul]
      rw [eMin, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, hQ.e27]
      congr 2
      ring
    have hrsp : rspOf st1.data = g 21 - 8#64 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ r4]
      show env.base 6 + BitVec.ofInt 64 (-8) = _
      rw [Env.base_eq h6, show BitVec.ofInt 64 (-8) = -8#64 by decide, ← BitVec.sub_eq_add_neg]
    have hrdi : reg st1.data .rdi = g 21 + BitVec.ofNat 64 4104 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ r1]
      show env.base 6 + BitVec.ofInt 64 4104 = _
      rw [Env.base_eq h6]
      rfl
    have hrsi : reg st1.data .rsi = envW m0 4 + BitVec.ofNat 64 (1536 * j) := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ r2, eSrc]
    have hrdx : (reg st1.data .rdx).toNat = 24 * (values.size - 64 * j) := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx _ r3, eLen, toNat_of (by omega)]
    have hww : writesWithin wG.S1 dirtyB = true := by
      have := eMc.1
      simp only [callOk2, Bool.and_eq_true] at this
      exact this.1.1.1.1.2
    have hmem1 : SameOutside m0.dmem st1.data.dmem (Wr S m0) :=
      hB.mem.trans (hm.sameOutside_within hA.wf hww) |>.mono fun a h =>
        h.elim id fun h => lim_wr hpre hS rfl hB hA.fixed (by decide) h
    have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    obtain ⟨hes, hw⟩ := vals_facts hpre
    have hl : (values.toList.flatMap E.toBytes).length = 24 * values.size := by
      rw [ProverAsm.Bus.X64.ProductsInto.flatMap_length_uniform _ ProverAsm.Bus.X64.ProductsInto.E.toBytes_length,
        Array.length_toList]
    have hesn := hes.1
    simp only [Array.length_toList] at hesn
    unfold NoWrap at hesn
    -- the padding at the call
    have hpad1 : ∀ e < 64, ∀ c < 3, ∀ t < 8,
        st1.data.dmem.get? (g 21 + BitVec.ofNat 64 (4104 + (24 * e + (8 * c + t)))) =
          some (Sym.byteOf (lwk c (1 : E)) t) := by
      intro e he c hc t ht
      rw [hm.mem 6 (g 21) 5696 h6 _ (by omega)]
      unfold memByte
      rw [pad_writes _ (by omega), show (24 * e + (8 * c + t)) % 24 / 8 = c by omega,
        show (24 * e + (8 * c + t)) % 8 = t by omega]
      show some (Sym.byteOf ((padS c).eval env) t) = _
      rw [pad_eval hpre hB rfl (Env.base_eq (show env.regions[5]? = some (g 20, 16) from rfl)) hc]
    -- the group's rows in the table, at the call
    have hrow1 : ∀ e c t, 24 * e + (8 * c + t) < 24 * (values.size - 64 * j) → c < 3 → t < 8 →
        st1.data.dmem.get? (envW m0 4 + BitVec.ofNat 64 (1536 * j) + BitVec.ofNat 64 (24 * e + (8 * c + t))) =
          some (Sym.byteOf (lwk c (values.getD (64 * j + e) 1)) t) := by
      intro e c t hi hc ht
      rw [addr_add, hmem1 _ (inp_not_wr hpre (by omega) (by
          have := hw (1536 * j + (24 * e + (8 * c + t))) (by omega)
          simpa only [off] using this)),
        ProverAsm.Bus.X64.ProductsInto.BytesAt.get? hes.2 (by rw [hl]; omega),
        show 1536 * j + (24 * e + (8 * c + t)) = 24 * (64 * j + e) + (8 * c + t) by omega,
        ProverAsm.Bus.X64.ProductsInto.inBytes_getElem? values.toList (by simp; omega) hc ht,
        lwk_eq hc, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      rfl
    have hsc : ∀ a, scratch st1.data Sm a → a.toNat < locTop m0 - 5704 := fun a h =>
      ((slot_stack hpre hS hSm hB hk0 hrsp).2.2 a h).2
    have eo : (g 21 + BitVec.ofNat 64 4104).toNat = (g 21).toNat + 4104 := toNat_add_ofNat _ _ (by omega)
    have l8 : (g 21 - 8#64).toNat = (g 21).toNat - 8 := ProverAsm.Commit.X64.toNat_sub_ofNat (n := 8) (by omega)
    have esrc : (envW m0 4 + BitVec.ofNat 64 (1536 * j)).toNat = (envW m0 4).toNat + 1536 * j :=
      toNat_add_ofNat _ _ (by omega)
    refine Eventually.monoR (vcall (Sc := Sm) (B := pc) (l := "memcpy") (o := 4104) (n := 1536)
      (P' := fun g d => LP S values ones eq task m0 j j g d ∧
        (PadAt values j d.dmem (g 21) ∧ Vertical.covered ones (16 * j) (16 * j + 16) = false))
      (Pc := fun m => MemcpyPre m ∧ StackOk m Sm ∧ DataRule rt (CopyMem Sm m) m)
      (Qc := fun m m' => UpToScratch Sm MemcpyPost m m' ∧ m'.df = false) hpre hS hSm
      hcpy rfl rfl hA (fun h => h.1.1.1) hm hpc hrsp
      (by omega) (fun q hq => (copyW_sub hrdi hrdx hq).imp_left fun h => by unfold InRange at h ⊢; omega) ?_ ?_ eMc.1 eMc.2 ?_) fun st2 h => ⟨_, h⟩
    · intro hstk hdf hmemA
      refine ⟨⟨(slot_stack hpre hS (Sc := 0) (by omega) hB hk0 hrsp).1, ?_, ?_, ?_, ?_, ?_, ?_⟩, hstk, slot_data hpre hS hSm hB hdf hmemA hrsp fun a ha => ?_⟩
      · show Mapped _ (reg st1.data .rdi) (reg st1.data .rdx).toNat
        rw [hrdi, hrdx]
        intro i hi
        rw [addr_add]
        exact (hm.kept_ro hA.wf) _ (hA.wf.mapped 6 (g 21) 5696 h6 (4104 + i) (by omega))
      · show Mapped _ (reg st1.data .rsi) (reg st1.data .rdx).toNat
        rw [hrsi, hrdx]
        intro i hi
        rw [addr_add]
        refine hk0 _ ?_
        rw [ProverAsm.Bus.X64.ProductsInto.BytesAt.get? hes.2 (by rw [hl]; omega),
          List.getElem?_eq_getElem (by rw [hl]; omega)]
        rfl
      · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
        unfold NoWrap
        rw [hrdi, hrdx, eo]
        omega
      · show NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat
        unfold NoWrap
        rw [hrsi, hrdx, esrc]
        omega
      · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat
        rw [hrdi, hrsi, hrdx]
        have hap := (TaskPre.within_off hpre.1 (by omega)
          (within_sub hw (o := 1536 * j) (len := 24 * (values.size - 64 * j)) (by omega))
          (by unfold NoWrap; rw [esrc]; omega) (by omega)).1
        unfold Apart at hap ⊢
        rw [TaskPre.rsp_sub_toNat hpre.1 le_rfl] at hap
        rw [eo, esrc]
        rw [esrc] at hap
        omega
      · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
        unfold Apart
        rw [hrdi, hrdx, hrsp, eo, l8]
        omega
      · rw [hrdi, hrdx, inRange_iff (by rw [eo]; omega), eo] at ha
        rw [scratch_iff hpre]
        omega
    · rintro m' ⟨⟨⟨dm, ⟨-, -, hso, hsv⟩, hscr⟩, hkept⟩, hdf⟩
      refine ⟨fun a ha => ?_, hkept, fun r hr => hsv.1 r hr, hdf⟩
      rw [hscr a fun h => ha (.inr h)]
      refine hso a fun h => ha (.inl ?_)
      rw [hrdi] at h
      unfold InRange at h ⊢
      rw [hrdx] at h
      omega
    · intro st2 hq hmem2 hdf2 _
      obtain ⟨⟨⟨dm, ⟨-, hbytes, hso, -⟩, hscr⟩, hkept⟩, -⟩ := hq
      have hg' : gC [] [] [] env st2.data = g := funext fun _ => rfl
      rw [hg']
      have hB' : Bs S m0 g st2.data := ⟨hdf2, hmem2, hB.loc, hB.ret, hB.got, hB.tab, hB.one⟩
      have hk2 : Kept m0.dmem st2.data.dmem := hk0.trans hkept
      refine ⟨fresh_by hpre.1 (labs_ok hpre) (by omega) hk2 ksB pc_kinds
          (fun r b len hr h => (no_new8 rfl hr h).elim)
          (fun r b len hr h => base_inK hpre hS hB' hA.fixed (c := pc) rfl r hr b len h), ?_, ?_,
        hA.p.1.keep hB' (fun _ _ => rfl) (fun _ _ => rfl), ?_, hnc⟩
      · intro q hq
        obtain rfl := List.mem_singleton.mp hq
        exact base_alias hB' (B := pc) rfl
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact base_bounds hpre hS hB' rfl q hq
        · exact al16_ok rfl h21 q hq
      · intro e he c hc t ht
        have hnsc : ¬scratch st1.data Sm (g 21 + BitVec.ofNat 64 (4104 + (24 * e + (8 * c + t)))) := fun h => by
          have := hsc _ h
          rw [toNat_add_ofNat _ _ (by omega)] at this
          omega
        have ea : g 21 + BitVec.ofNat 64 (4104 + (24 * e + (8 * c + t))) =
            reg st1.data .rdi + BitVec.ofNat 64 (24 * e + (8 * c + t)) := by
          rw [hrdi, addr_add]
        rw [hscr _ hnsc]
        by_cases hin : 24 * e + (8 * c + t) < 24 * (values.size - 64 * j)
        · rw [ea, hbytes _ (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; rw [hrdx]; exact hin)]
          simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
          rw [hrsi, hrow1 e c t hin hc ht, Option.getD_some]
        · rw [hso _ (fun h => hin (by
              rw [ea] at h
              unfold InRange at h
              rw [BitVec.add_comm, BitVec.add_sub_cancel, hrdx, toNat_of (by omega)] at h
              exact h)),
            hpad1 e he c hc t ht, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]

/-- **The padded copy** to the block's test: the slots' lanes are the group's. -/
theorem c_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) pc
      (fun g d => LP S values ones eq task m0 j j g d ∧
        (PadAt values j d.dmem (g 21) ∧ Vertical.covered ones (16 * j) (16 * j + 16) = false)) g st) :
    Eventually C.tr (fun st =>
      AtL k S values ones eq task m0 bt j j (fun g' => Slots (Vertical.load values j) g' ∧
        Vertical.covered ones (16 * j) (16 * j + 16) = false) st) st := by
  obtain ⟨⟨⟨-, hQ⟩, -, -⟩, hpad, hnc⟩ := hA.p
  let env := pc.envAt k g st.data
  have hA' : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) pc
      (fun g d => LP S values ones eq task m0 j j g d ∧ True) g st := { hA with p := ⟨hA.p.1, trivial⟩ }
  refine At2.walkWr hp hA' (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.1.1) (cuts := gcuts) (jt := jt) wPc ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  refine .done _ ⟨_, lstep (B := bt) (al := eqAl) hpre hS hA' rfl rfl rfl rfl hm hpc ePc σSlots_keys ksS bt_kinds rfl
    ?_ ?_ (fun q hq => by cases hq) rfl ⟨fun s hs i hi => ?_, hnc⟩⟩
  · intro r b len hr h
    obtain ⟨rfl, rfl, rfl⟩ := new8 (B := bt) rfl hr h
    show InK S inp (outs m0) labRs m0 _ (gOf (σSlots 6 4104) env 23) 80 ∧ 0 < 80
    rw [show gOf (σSlots 6 4104) env 23 = g 23 from gOf_none (lookup_none_of_ne fun q hq e => by
      have := σSlots_keys q hq; omega), hQ.e23]
    exact eqh_obj hpre
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    show gOf (σSlots 6 4104) env 23 = (bt.envAt k (gOf (σSlots 6 4104) env) st'.data).base 8 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (bt.envAt k (gOf (σSlots 6 4104) env) st'.data).regions[8]? =
      some (gOf (σSlots 6 4104) env 23, 80) from rfl), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · rw [gOf_some (slots_lookup slotsLookup_pad hs hi), gv_load _ _ _ _ _ (by omega) (by omega) hi]
    show env.load 6 (4104 + slotOff s i) 8 = _
    apply ProverAsm.Bus.X64.ProductsInto.Kernel.load_of_byteOf
    intro t ht
    rw [Env.base_eq (show env.regions[6]? = some (g 21, 5696) from rfl),
      show 4104 + slotOff s i + t = 4104 + (24 * (8 * (4 * (s % 6 / 3) + i) + s / 6) + (8 * (s % 3) + t)) by
        unfold slotOff; omega]
    exact hpad _ (by omega) _ (by omega) t ht

end

end

end ProverAsm.Bus.X64.Products.VMessage
