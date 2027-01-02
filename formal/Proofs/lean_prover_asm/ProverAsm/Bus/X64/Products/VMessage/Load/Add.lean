module

public import ProverAsm.Bus.X64.Products.VMessage.Load.Block
public meta import ProverAsm.Bus.X64.Products.VMessage.Load.Block

/-!
# `vertical::message`'s task: the group added

`LPm`: the loop's facts at a message `m` (`LP` is them at `msgAt n`). `k_step`: from the block
current `bk` (the message `m`, the group's slots, the shift) the `eq` factors' index `j mod 2^shift`
in range (`LoFits`) goes to the block's entry `k0` with `Qk`; `panic_bounds_check` never. `a_step`: then
the block (`block_spec`) to the loop's head with the group added (`msgAt_add`: `preM`'s sums, `addTwo`).
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.ProductsInto (badd bmul bshl bult band)
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- The message the group is added to: `msgAt j`, flushed into its new block if the group's block
is another (`Message::add`'s first step). -/
def preM (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) (task j : Nat) : Vertical.Message :=
  let m := msgAt values ones eq task j
  if j / 2 ^ shiftOf eq ≠ m.block then { Vertical.Message.flush eq m with block := j / 2 ^ shiftOf eq } else m

/-- The loop's facts at a message `m`: `Bs`, `LoopQ` of `m`, `PH`'s accumulators `m`'s sums. -/
def LPm [Kraken.Labels] (S : Nat) (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) (task : Nat)
    (m0 : MachineData) (j : Nat) (m : Vertical.Message) : (Nat → BitVec 64) → MachineData → Prop :=
  PH (fun g d => Bs S m0 g d ∧ LoopQ values ones eq task m0 j m g) (msgN m.sums)

end

public section

/-- **The group added**: `msgAt (j + 1)` is `preM j` with `addTwo`'s sums. -/
theorem msgAt_add {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {task j : Nat}
    (hlo : task * Vertical.TASK ≤ j) (hnc : Vertical.covered ones (16 * j) (16 * j + 16) = false) :
    msgAt values ones eq task (j + 1) = { preM values ones eq task j with
      sums := addTwo (Vertical.load values j) (eqF eq j) (preM values ones eq task j).sums } := by
  rw [msgAt_succ hlo, stepM, hnc]
  rfl

/-- `LoopQ` reads a message's block and totals only. -/
theorem LoopQ.sums {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {task : Nat} {m0 : MachineData}
    {j : Nat} {m : Vertical.Message} {g : Nat → BitVec 64} (h : LoopQ values ones eq task m0 j m g) (s : Msg) :
    LoopQ values ones eq task m0 j { m with sums := s } g :=
  ⟨h.e23, h.e25, h.e26, h.e27, h.e28, h.e31, h.grp, h.r13, h.lo, h.hi, h.blk, h.tot⟩

theorem k0_kinds : kindsOk k0 ksS 8 = true := by decide

/-- `bzhi` by a count below 64: the low bits. -/
theorem bzhi_eq (x : BitVec 64) {s : Nat} (hs : s < 64) :
    BinOp.apply .bzhi .W64 x (BitVec.ofNat 64 s) = BitVec.ofNat 64 (x.toNat % 2 ^ s) := by
  simp only [BinOp.apply, low, ext, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.setWidth Width.W8.bits (BitVec.ofNat 64 s)).toNat = s := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    show s % 2 ^ 64 % 2 ^ 8 = s
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h64 : x.toNat % 2 ^ s < 2 ^ Width.W64.bits :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (show s ≤ 64 by omega))
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]

section
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S [(reg m0 .rdi, 96)] m0)]

/-- The `SplitEq`'s header's 80 bytes are among the task's inputs. -/
theorem eqh_within (hpre : VMessagePre rt S values ones eq task inp m0) :
    Within inp (envW m0 1) 80 := by
  obtain ⟨g, e, op, vp, -, he, -, -, -, -, -, -, -, hsp, -, -, -, -, -, -⟩ := env_m0 hpre
  have : envW m0 1 = e := ProverAsm.Bus.X64.FoldWindow.ptr_word he
  rw [this]
  exact hsp.1.2.1

/-- The shift is below 64. -/
theorem shift_lt (hpre : VMessagePre rt S values ones eq task inp m0) : shiftOf eq < 64 := by
  have := hpre.2.2.2.2.1.2.1
  unfold shiftOf
  omega

/-- **The block current** to the block's entry: the `eq` factors' index in range (`LoFits`), never the panic. -/
theorem k_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {j : Nat} {m : Vertical.Message} {G : Vertical.Group} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) bk
      (fun g d => LPm S values ones eq task m0 j m g d ∧ (Slots G g ∧ (g 32).toNat = shiftOf eq)) g st) :
    Eventually C.tr (fun st =>
      ∃ g', At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) k0
        (PB (Qk S values ones eq task m0 j m) G (eqF eq j) F0 (msgN m.sums)) g' st) st := by
  obtain ⟨⟨⟨hB, hQ⟩, ⟨h22, h21, h19⟩, hI⟩, hs, h32⟩ := hA.p
  have hf := hA.fixed
  obtain ⟨h56, h64, -, hnw, hal, hw, hx⟩ := eq8_facts hpre
  have hsh := shift_lt hpre
  have hj := hQ.grp_lt hpre.2.2.2.1
  have hwh := eqh_within hpre
  have hjm := Nat.mod_le j (2 ^ shiftOf eq)
  unfold NoWrap at hnw
  let env := bk.envAt k g st.data
  have hb8 : env.base 8 = envW m0 1 := by
    rw [Env.base_eq (show env.regions[8]? = some (g 23, 80) from rfl), hQ.e23]
  have L56 : env.load 8 56 8 = eqP m0 := by
    rw [load_inp hpre (by omega) hB rfl (rr := 8) (o := 56) (by rw [hb8]) (within_sub hwh (by omega)) h56]
    exact (ofNat_toNat64 _).symm
  have L64 : env.load 8 64 8 = BitVec.ofNat 64 (eq.lo.size / 8) :=
    load_inp hpre (by omega) hB rfl (rr := 8) (o := 64) (by rw [hb8]) (within_sub hwh (by omega)) h64
  have hlo : BinOp.apply .bzhi .W64 (g 29) (g 32) = BitVec.ofNat 64 (j % 2 ^ shiftOf eq) := by
    rw [show g 32 = BitVec.ofNat 64 (shiftOf eq) by rw [ofNat_toNat64 (g 32), h32], bzhi_eq _ hsh, hQ.grp]
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.1.1) (cuts := gcuts) (jt := jt) wKk ⟨rfl, trivial, trivial⟩ ?_
  have hfl : j % 2 ^ shiftOf eq < eq.lo.size / 8 := by
    have h1 := hpre.2.2.2.2.2.2.1
    unfold LoFits at h1
    have h2 := hQ.hi
    have h3 : lastG values task ≤ (values.size + 63) / 64 := Nat.min_le_right _ _
    have h4 := Nat.mod_lt j (Nat.two_pow_pos (shiftOf eq))
    unfold shiftOf at h4 hjm ⊢
    generalize j % 2 ^ (eq.loBits - 3) = M at h4 hjm ⊢
    generalize 2 ^ (eq.loBits - 3) = P at h1 h4
    omega
  refine ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `panic_bounds_check`: never, the index is below `lo8`'s length (`LoFits`)
    have c := hc.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .bzhi .W64 (g 29) (g 32)) (env.load 8 64 8)) = true at c
    rw [hlo, L64, bult, toNat_of (by omega), toNat_of (by omega)] at c
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c
    exact absurd hfl c
  have c := hc.1
  change (!CmpOp.apply .ult .W64 (BinOp.apply .bzhi .W64 (g 29) (g 32)) (env.load 8 64 8)) = false at c
  rw [hlo, L64, bult, toNat_of (by omega), toNat_of (by omega)] at c
  have hlt : j % 2 ^ shiftOf eq < eq.lo.size / 8 := by simpa using c
  have E34 : BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BinOp.apply .bzhi .W64 (g 29) (g 32))
      (BinOp.apply .mul .W64 (BinOp.apply .bzhi .W64 (g 29) (g 32)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6) =
      BitVec.ofNat 64 (192 * (j % 2 ^ shiftOf eq)) := by
    rw [hlo, bmul, badd, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, bshl _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_of (by omega), toNat_of (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have G35 : gOf σK env 35 = eqP m0 + BitVec.ofNat 64 (192 * (j % 2 ^ shiftOf eq)) := by
    show BinOp.apply .add .W64 (env.load 8 56 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
      (BinOp.apply .bzhi .W64 (g 29) (g 32)) (BinOp.apply .mul .W64 (BinOp.apply .bzhi .W64 (g 29) (g 32))
        (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6)) = _
    rw [badd, L56, E34]
  have t35 : (gOf σK env 35).toNat = (eqP m0).toNat + 192 * (j % 2 ^ shiftOf eq) := by
    rw [G35, toNat_add_ofNat _ _ (by omega)]
  have keep : ∀ i, (i < 33 ∨ 36 ≤ i) → gOf σK env i = g i := fun i hi =>
    gOf_none (lookup_none_of_ne fun q hq e => by simp only [σK, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> simp at e <;> omega)
  have hr := fstep (B := k0) (σ := σK) (Q' := fun g' _ => (Fixed m0 48 g' ∧ LoopQ values ones eq task m0 j m g' ∧
      (g' 32).toNat = shiftOf eq ∧ j % 2 ^ shiftOf eq < eq.lo.size / 8 ∧
      g' 35 = eqP m0 + BitVec.ofNat 64 (192 * (j % 2 ^ shiftOf eq))) ∧ BlkG g' ∧
      FactsHold (arith 8 G (eqF eq j)) F0 g' ∧ AccInv F0 g' (msgN m.sums))
    hpre hS hA (fun h => h.1.1.1) rfl rfl rfl rfl hm hpc eK.1 (List.append_nil _).symm
    (fun a h => by obtain ⟨q, hq, -⟩ := h; cases hq) (by decide) (by decide) eK.2 ksS k0_kinds rfl ?_ ?_ ?_ ?_
  · exact .done _ ⟨_, { hr with p := ⟨⟨hr.p.1, hr.p.2.1⟩, hr.p.2.2⟩ }⟩
  · intro r b len hr8 h
    obtain ⟨rfl, rfl, rfl⟩ := new8 (B := k0) rfl hr8 h
    show InK S inp (outs m0) labRs m0 .rd (gOf σK env 35) 192 ∧ 0 < 192
    obtain ⟨h0, h1⟩ := hx _ hlt
    refine ⟨inK_inp (by unfold NoWrap; rw [t35]; omega) (fun t ht => ?_)
      (by rw [G35]; exact within_sub hw (by omega)), by decide⟩
    rw [G35, addr_add]
    by_cases h96 : t < 96
    · have := x4At_mapped h0 t h96
      simp only [off] at this
      rwa [addr_add] at this
    · have := x4At_mapped h1 (t - 96) (by omega)
      simp only [off] at this
      rwa [addr_add, addr_add, show 192 * (j % 2 ^ shiftOf eq) + (96 + (t - 96)) = 192 * (j % 2 ^ shiftOf eq) + t by
        omega] at this
  · intro _ q hq
    simp only [List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (gOf σK env 33) (gOf σK env 34) =
      (k0.envAt k (gOf σK env) st'.data).base 8 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (k0.envAt k (gOf σK env) st'.data).regions[8]? = some (gOf σK env 35, 192) from rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    show (BinOp.apply .and .W64 ((k0.envAt k (gOf σK env) st'.data).base 8 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 (32 - 1))).toNat < 1
    rw [Env.base_eq (show (k0.envAt k (gOf σK env) st'.data).regions[8]? = some (gOf σK env 35, 192) from rfl),
      band, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
      show (BitVec.ofNat 64 (32 - 1)).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, t35]
    omega
  · refine ⟨⟨hf.of_low fun i hi => keep i (by omega),
      hQ.keep (fun i hi => keep i (by omega)) (fun i hi => keep _ (by omega)),
      by rw [keep 32 (by omega)]; exact h32, hlt, G35⟩,
      ⟨by rw [keep 22 (by omega), keep 21 (by omega)]; exact h22, rfl, by rw [keep 21 (by omega)]; exact h21,
        by rw [keep 19 (by omega)]; exact h19, by rw [t35]; omega⟩,
      factsHold_F0 fun s hs48 i hi => by rw [keep _ (by omega)]; exact hs s hs48 i hi,
      accInv_F0 (accInv_ext (fun i hi => keep (300 + i) (by omega)) hI)⟩

/-- **The group added**: from the block current, through the block, to the loop's head with group
`j` counted. -/
theorem a_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) bk
      (fun g d => LPm S values ones eq task m0 j (preM values ones eq task j) g d ∧
        (Slots (Vertical.load values j) g ∧ (g 32).toNat = shiftOf eq)) g st)
    (hnc : Vertical.covered ones (16 * j) (16 * j + 16) = false) :
    Eventually C.tr (fun st =>
      AtL k S values ones eq task m0 head j (j + 1) (fun _ => True) st) st := by
  have hlo := hA.p.1.1.2.lo
  have e := msgAt_add (values := values) (eq := eq) hlo hnc
  refine Eventually.bindR (k_step hp hpre hS hA) fun st1 ⟨g1, h1⟩ => ?_
  have hW : ∀ M, BlkW C k0.toCut m0 48 (Qk S values ones eq task m0 j M) := fun _ => ⟨fun _ _ hf hq => wr_at hpre.1.2.1 hS hf hq.1⟩
  refine Eventually.monoR (block_spec hp (qkeep hpre hS)
    (Q' := fun g d => Bs S m0 g d ∧ LoopQ values ones eq task m0 j (msgAt values ones eq task (j + 1)) g)
    ?_ (loadsOk hpre (by omega)) h1) fun st2 ⟨g2, _, h2⟩ => ⟨g2, { h2 with p := ⟨?_, trivial⟩ }⟩
  · rintro g g' d d' hl hm hso hdf ⟨hB, hf, hQ, -⟩
    refine ⟨⟨by rw [hdf]; exact hB.df, hB.mem.trans hso |>.mono fun a h => h.elim id fun h =>
        lim_wr hpre hS (A := k0) rfl hB hf (lim := dirtyB) (by decide) h,
      by rw [hl 21 (by omega)]; exact hB.loc, by rw [hl 22 (by omega), hl 21 (by omega)]; exact hB.ret,
      by rw [hl 18 (by omega)]; exact hB.got, by rw [hl 19 (by omega)]; exact hB.tab,
      by rw [hl 20 (by omega)]; exact hB.one⟩, ?_⟩
    rw [e]
    exact (hQ.keep (fun i hi => hl i (by omega)) hm).sums _
  · have es : (msgAt values ones eq task (j + 1)).sums =
        addTwo (Vertical.load values j) (eqF eq j) (preM values ones eq task j).sums := by rw [e]
    show PH _ (msgN (msgAt values ones eq task (j + 1)).sums) g2 st2.data
    rw [es]
    exact h2.p

end

end

end ProverAsm.Bus.X64.Products.VMessage
