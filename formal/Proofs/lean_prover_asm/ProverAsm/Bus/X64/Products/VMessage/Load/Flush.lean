module

public import ProverAsm.Bus.X64.Products.VMessage.Load.Add
public import ProverAsm.Bus.X64.Products.VMessage.Call
public import ProverAsm.Bus.X64.Kit
public meta import ProverAsm.Bus.X64.Products.VMessage.Load.Walks

/-!
# `vertical::message`'s task: the block's test

`t_step`: from the block's test `bt`, the group's block the message's (to the block current `bk`,
the message `msgAt j`), else `flush` (`FlushSpec`) and the new block stored (to `bk`, the message
`preM j`). The message's words at the call are `flush`'s `Message` (`msg_at`).
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.ProductsInto (badd bshr beq64)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

public section

/-- The shift as the code computes it, `(61 + loBits) & 63` in 32 bits. -/
theorem sh_val : ∀ n < 67, 3 ≤ n →
    BinOp.apply .and .W32 (BinOp.apply .add .W32 (BitVec.ofNat 64 61) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 63) =
      BitVec.ofNat 64 (n - 3) := by
  decide

/-- The accumulators' ghosts: word `w` of coefficient `c` of accumulator `k` at `300 + 12 k + 4 c + w`. -/
theorem accGhost : ∀ k < 4, ∀ c < 3, ∀ w < 4, ghostOf accFacts (.acc k c w) = some (300 + 12 * k + 4 * c + w) := by
  decide

/-- The message's block: a group's of the task, `first` or one below `n`, shifted. -/
theorem msgAt_block {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {task : Nat} :
    ∀ n, ∃ g, (g = task * Vertical.TASK ∨ g < n) ∧
      (msgAt values ones eq task n).block = g / 2 ^ (eq.loBits - 3)
  | 0 => ⟨task * Vertical.TASK, .inl rfl, by unfold msgAt; rw [show 0 - task * Vertical.TASK = 0 by omega]; rfl⟩
  | n + 1 => by
    by_cases h : task * Vertical.TASK ≤ n
    · rw [msgAt_succ h, stepM]
      obtain ⟨g, hg, e⟩ := msgAt_block (values := values) (ones := ones) (eq := eq) (task := task) n
      split
      · exact ⟨g, hg.imp_right (by omega), e⟩
      · simp only [Vertical.Message.add]
        split
        · exact ⟨n, .inr (by omega), rfl⟩
        · exact ⟨g, hg.imp_right (by omega), e⟩
    · refine ⟨task * Vertical.TASK, .inl rfl, ?_⟩
      unfold msgAt
      rw [show n + 1 - task * Vertical.TASK = 0 by omega]
      rfl

/-- The message's block is below `hi`'s size. -/
theorem msgAt_block_lt {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {task n : Nat}
    (hf : task * Vertical.TASK < (values.size + 63) / 64) (hfit : EqFits eq ((values.size + 63) / 64))
    (hn : n ≤ (values.size + 63) / 64) : (msgAt values ones eq task n).block < eq.hi.size := by
  obtain ⟨g, hg, e⟩ := msgAt_block (values := values) (ones := ones) (eq := eq) (task := task) n
  rw [e]
  exact Nat.lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hfit.2.2

/-- `preM` when the group's block is the message's. -/
theorem preM_same {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {task j : Nat}
    (h : j / 2 ^ shiftOf eq = (msgAt values ones eq task j).block) :
    preM values ones eq task j = msgAt values ones eq task j := by
  simp [preM, h]

/-- `preM` when the group's block is another. -/
theorem preM_new {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {task j : Nat}
    (h : j / 2 ^ shiftOf eq ≠ (msgAt values ones eq task j).block) :
    preM values ones eq task j =
      { Vertical.Message.flush eq (msgAt values ones eq task j) with block := j / 2 ^ shiftOf eq } := by
  simp [preM, h]

section
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-- **A `w`-byte load of a `usize`** of the task's input, below `2 ^ (8 w)`, while `Bs` holds. -/
theorem loadW_inp (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S m0 g d) {env : Env} (h0 : env.mem0 = d.dmem)
    {rr o : Nat} {a : BitVec 64} (ha : env.base rr + BitVec.ofNat 64 o = a) (hw : Within inp a 8) {n w : Nat}
    (hu : UsizeAt m0.dmem a n) (hw8 : w ≤ 8) (hn : n < 2 ^ (8 * w)) : env.load rr o w = BitVec.ofNat 64 n := by
  have hb := ProverAsm.Bus.X64.bytes_of_usizeAt hu
  have hbs : BytesAt env.mem0 (env.base rr + BitVec.ofNat 64 o)
      ((List.range w).map fun i => Sym.byteOf (BitVec.ofNat 64 n) (0 + i)) := fun i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [ha, h0, hB.mem _ (inp_not_wr hpre hS (hw i (by omega))), hb i (by omega)]
    simp
  rw [Env.load_of_bytesAt (by simp) hbs, ofBytes_byteOf, BitVec.ofInt_natCast, toNat_of hu.1]
  congr 1
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt hn

/-- **The shift** at a cut with the `SplitEq`'s header as region 8. -/
theorem shS_eval (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S m0 g d) {env : Env} (h0 : env.mem0 = d.dmem)
    (hb8 : env.base 8 = envW m0 1) : shS.eval env = BitVec.ofNat 64 (shiftOf eq) := by
  obtain ⟨-, -, h72, -⟩ := eq8_facts hpre
  have hf := hpre.2.2.2.2.1
  have L : env.load 8 72 4 = BitVec.ofNat 64 eq.loBits :=
    loadW_inp hpre hS hB h0 (by rw [hb8]) (within_sub (eqh_within hpre) (by omega)) h72 (by decide)
      (Nat.lt_of_lt_of_le hf.2.1 (by decide))
  show BinOp.apply .and .W32 (BinOp.apply .add .W32 (BitVec.ofNat 64 61) (env.load 8 72 4)) (BitVec.ofNat 64 63) = _
  rw [L, sh_val _ hf.2.1 hf.1]
  rfl

omit [Host] in
/-- A group shifted right by the shift: its block. -/
theorem shr_grp {g : Nat → BitVec 64} {j s : Nat} (h29 : (g 29).toNat = j) (hs : s < 64) :
    BinOp.apply .shr .W64 (g 29) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (j / 2 ^ s) := by
  have hj : j < 2 ^ 64 := h29 ▸ (g 29).isLt
  rw [bshr _ hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h29,
    toNat_of (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hj)]

end


theorem gC_low [Kraken.Labels] {σ : List (Nat × Sym)} {resM : List (Nat × Nat × Nat)} {env : Env} {d : MachineData}
    {j : Nat} (h1 : resM.find? (fun x => x.2.2 == j) = none) (h2 : σ.lookup j = none) :
    gC σ [] resM env d j = env.vars j := by
  unfold gC
  simp only [List.find?_nil]
  rw [h1]
  exact gOf_none h2

theorem gC_sym [Kraken.Labels] {σ : List (Nat × Sym)} {resM : List (Nat × Nat × Nat)} {env : Env} {d : MachineData}
    {j : Nat} {T : Sym} (h1 : resM.find? (fun x => x.2.2 == j) = none) (h2 : σ.lookup j = some T) :
    gC σ [] resM env d j = T.eval env := by
  unfold gC
  simp only [List.find?_nil]
  rw [h1]
  exact gOf_some h2

theorem gC_res [Kraken.Labels] {σ : List (Nat × Sym)} {resM : List (Nat × Nat × Nat)} {env : Env} {d : MachineData}
    {j r o : Nat} (h : resM.find? (fun x => x.2.2 == j) = some (r, o, j)) :
    gC σ [] resM env d j = word d.dmem (env.base r + BitVec.ofNat 64 o) := by
  unfold gC
  simp only [List.find?_nil]
  rw [h]

theorem resF_find : ∀ q < 60, resF.find? (fun x => x.2.2 == 300 + q) = some (6, 1792 + 8 * q, 300 + q) := by
  decide

theorem resF_none {j : Nat} (h : j < 300 ∨ 360 ≤ j) : resF.find? (fun x => x.2.2 == j) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [resF, List.mem_map, List.mem_range] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  simp only [beq_iff_eq]
  omega

/-- The ghost of the `Message`'s word `q` at the block's test: the accumulators', the totals', the
block's, the `SplitEq`'s address's. -/
@[expose] def msgG (q : Nat) : Nat := if q < 60 then 300 + q else if q = 60 then 24 else 23

theorem msg_mem : ∀ q < 62, (⟨6, 1792 + 8 * q, 8, .var (msgG q)⟩ : Write) ∈ bt.words := by
  decide

/-- An element list's bytes from its limbs' words. -/
theorem esAt_of_words {d : DataMem} {a : BitVec 64} {xs : List E} (hnw : NoWrap a (24 * xs.length))
    (h : ∀ e < xs.length, ∀ c < 3, ∀ t < 8,
      d.get? (a + BitVec.ofNat 64 (24 * e + (8 * c + t))) = (xs.flatMap E.toBytes)[24 * e + (8 * c + t)]?) :
    EsAt d a xs := by
  refine ⟨hnw, fun i hi => ?_⟩
  have hl : (xs.flatMap E.toBytes).length = 24 * xs.length :=
    ProverAsm.Bus.X64.ProductsInto.flatMap_length_uniform _ ProverAsm.Bus.X64.ProductsInto.E.toBytes_length xs
  have := h (i / 24) (by omega) (i % 24 / 8) (by omega) (i % 8) (by omega)
  rw [show 24 * (i / 24) + (8 * (i % 24 / 8) + i % 8) = i by omega, List.getElem?_eq_getElem hi] at this
  exact this

/-- An element list's limbs' words from its bytes. -/
theorem word_of_esAt {d : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs) {e c : Nat}
    (he : e < xs.length) (hc : c < 3) :
    word d (a + BitVec.ofNat 64 (24 * e + 8 * c)) = lwk c xs[e] := by
  rw [lwk_eq hc]
  apply ProverAsm.Commit.X64.word_of_bytes
  intro t ht
  have hl : (xs.flatMap E.toBytes).length = 24 * xs.length :=
    ProverAsm.Bus.X64.ProductsInto.flatMap_length_uniform _ ProverAsm.Bus.X64.ProductsInto.E.toBytes_length xs
  rw [addr_add, h.2 _ (by rw [hl]; omega), ← Option.some_inj, ← List.getElem?_eq_getElem,
    show 24 * e + 8 * c + t = 24 * e + (8 * c + t) by omega,
    ProverAsm.Bus.X64.ProductsInto.inBytes_getElem? xs he hc ht]

section
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

omit [Host] in
/-- A `Vec<F192>` of the task's input, its header and buffer among the inputs: as at the entry in any
memory that agrees there. -/
theorem vecE_keep {d : DataMem} (hk : ∀ a, inp a → d.get? a = m0.dmem.get? a) {a p : BitVec 64}
    {xs : List E} (h : VecEAt m0.dmem a p xs) (ha : Within inp a 24) (hp : Within inp p (24 * xs.length)) :
    VecEAt d a p xs := by
  obtain ⟨⟨cap, h0, h8, h16, hr⟩, hnw, hb⟩ := h
  have u : ∀ {o n : Nat}, o + 8 ≤ 24 → UsizeAt m0.dmem (off a o) n → UsizeAt d (off a o) n := fun {o n} ho hu =>
    ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => hk _ (by
      have := ha (o + i) (by omega)
      simpa only [off, addr_add] using this)
  have hl : (xs.flatMap E.toBytes).length = 24 * xs.length :=
    ProverAsm.Bus.X64.ProductsInto.flatMap_length_uniform _ ProverAsm.Bus.X64.ProductsInto.E.toBytes_length xs
  refine ⟨⟨cap, ?_, u (by omega) h8, u (by omega) h16, hr⟩, hnw, fun i hi => (hk _ (hp i (by omega))).trans (hb i hi)⟩
  have := @u 0 _ (by omega) (by rwa [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  rwa [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- **The `SplitEq` for `flush`**, in any memory that agrees with the entry's on the inputs: at the
environment's word 1, its `hi` buffer among the inputs. -/
theorem splitEq_keep (hpre : VMessagePre rt S values ones eq task inp m0) {d : DataMem}
    (hk : ∀ a, inp a → d.get? a = m0.dmem.get? a) :
    SplitEqAt d (envW m0 1) eq ∧ ∀ q p, VecEAt d (off (envW m0 1) 24) q eq.hi.toList →
      InRange q (24 * eq.hi.size) p → inp p := by
  obtain ⟨g, e, op, vp, -, he, -, -, -, -, -, -, -, hsp, -, -, -, -, -, -⟩ := env_m0 hpre
  have h1 : envW m0 1 = e := ProverAsm.Bus.X64.FoldWindow.ptr_word he
  rw [h1]
  obtain ⟨⟨⟨-, -, h72⟩, hw80, lp, hp, hlo, hhi, hwl, hwh⟩, -⟩ := hsp
  have w24 : Within inp (off e 24) 24 := fun i hi => by
    have := hw80 (24 + i) (by omega); simpa only [off, addr_add] using this
  have hhi' := vecE_keep hk hhi w24 (by simpa using hwh)
  refine ⟨⟨⟨lp, vecE_keep hk hlo (fun i hi => hw80 i (by omega)) (by simpa using hwl)⟩, ⟨hp, hhi'⟩,
    ProverAsm.Bus.X64.UsizeAt.of_eq h72 fun i hi => hk _ (by
      have := hw80 (72 + i) (by omega); simpa only [off, addr_add] using this)⟩, fun q p hq hin => ?_⟩
  have eq' : q = hp := by
    obtain ⟨-, -, hq8, -⟩ := hq.1
    obtain ⟨-, -, hh8, -⟩ := hhi'.1
    have a := ProverAsm.Bus.X64.word_of_usizeAt hq8
    rw [ProverAsm.Bus.X64.word_of_usizeAt hh8] at a
    rw [ofNat_toNat64 q, ofNat_toNat64 hp, a]
  subst eq'
  have hnw := hq.2.1
  simp only [Array.length_toList] at hnw
  unfold NoWrap at hnw
  rw [inRange_iff (by omega)] at hin
  obtain ⟨i, hi, rfl⟩ := addr_of_range hin.1 hin.2
  exact hwh i (by simpa using hi)

/-- **The `SplitEq`'s 80 bytes for `flush`**: not wrapping, apart from a `Message` on the task's
stack at `a`. -/
theorem splitEq_apart (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 48 ≤ S) {a : BitVec 64}
    (ha1 : (rspOf m0).toNat - S ≤ a.toNat) (ha2 : a.toNat + 480 ≤ (rspOf m0).toNat) :
    NoWrap (envW m0 1) 80 ∧ ∀ p, InRange (envW m0 1) 80 p → ¬ InRange a 480 p := by
  obtain ⟨g, e, op, vp, -, he, -, -, -, -, -, -, -, hsp, -, -, -, -, -, -⟩ := env_m0 hpre
  have h1 : envW m0 1 = e := ProverAsm.Bus.X64.FoldWindow.ptr_word he
  have hw := eqh_within hpre
  rw [h1] at hw ⊢
  have hnw : NoWrap e 80 := hsp.2.1
  refine ⟨hnw, fun p hp hpa => ?_⟩
  unfold NoWrap at hnw
  rw [inRange_iff (by omega)] at hp
  obtain ⟨i, hi, rfl⟩ := addr_of_range hp.1 hp.2
  have hwi := hw i hi
  simp only [off] at hwi
  apply inp_not_wr hpre hS hwi
  left
  rw [scratch_iff hpre]
  rw [inRange_iff (by have := TaskPre.stack hpre.1; omega)] at hpa
  omega

end

end

end ProverAsm.Bus.X64.Products.VMessage
