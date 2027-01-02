module

public import ProverAsm.Whir.Rec.Weights.DenseTens
import all ProverAsm.Whir.Rec.Weights.DenseLoopWalks
import ProverAsm.Whir.Rec.Weights.SegTac
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Whir.Rec.Weights.DenseLow
import ProverAsm.Whir.Rec.Weights.DenseRoomCalls
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: a query's tensors in the two buffers (x86-64)

- `low_tens`: from directive 5287 to directive 5356, the low tensor.
- `copy_loop`: from there to directive 5369, its copy into the query's column of the low tensors' buffer.
- `high_tens`: from there to directive 5194, the high tensor behind the other queries'.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open ProverAsm.FieldE (mul64)
open ProverX64V3Clmul.Whir.EvalSk (sh ev_xor)
open ProverAsm.Commit.X64.Standard (mulT eval_mulT)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The buffer of rows of `p` words with the first `j` words of column `i` from `G`. -/
def colF (p i : Nat) (F G : Nat → Nat) (j x : Nat) : Nat := if x % p = i ∧ x / p < j then G (x / p) else F x

end

public section

theorem down8 (u : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (BitVec.ofNat 64 (8 * (u + 1))) = BitVec.ofNat 64 (8 * u) := by
  rw [ProverAsm.Commit.X64.Keep.add_nat, show 18446744073709551608 + 8 * (u + 1) = 8 * u + 2 ^ 64 by omega, BitVec.ofNat_add, show BitVec.ofNat 64 (2 ^ 64) = 0#64 from rfl, BitVec.add_zero]

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 : MachineData} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 st st' : MachineState}

set_option maxHeartbeats 1600000 in
/-- **The low tensor of a query**, in the block `c`; `n` is the block of its values `X`. -/
theorem low_tens (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (hsub : ∀ x ∈ own1, x ∈ own) {n c : BitVec 64 × Nat} (hc : c ∈ own) (hc1 : c ∉ own1) (hn : n ∈ own1) {lo mu i : Nat} (hlo : lo ≤ mu) (hmu : mu < 31)
    (hnn : n.2 = 8 * mu) (hcc : c.2 = 8 * 2 ^ lo) {X : Nat → K} (w48 : FrWord m0 48 27 st.data) (w56 : FrWord m0 56 0 st.data) (w160 : FrWord m0 160 mu st.data) (w288 : FrWord m0 288 (2 ^ lo) st.data) (w296 : FrWord m0 296 c.1.toNat st.data)
    (w552 : FrWord m0 552 lo st.data) (hX : Has mu (fun j ↦ kn (X j)) n.1 st.data) {x12 : BitVec 64} (r13 : reg st.data .r13 = n.1) (r12 : reg st.data .r12 = x12) (r15 : reg st.data .r15 = BitVec.ofNat 64 i)
    (hpc : st.pc = Host.addrOf (k + 5287)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own1 recFrame σ' lines' own [(16, 32), (96, 112), (200, 208), (304, 312)] st'.data → st'.pc = Host.addrOf (k + 5356) → reg st'.data .rcx = BitVec.ofNat 64 0 → reg st'.data .r15 = BitVec.ofNat 64 i →
      reg st'.data .rax = c.1 → reg st'.data .rbx = BitVec.ofNat 64 (8 * 2 ^ lo) → reg st'.data .r8 = BitVec.ofNat 64 (i + 1) → reg st'.data .r12 = off x12 8 → Has (2 ^ lo) (fun j ↦ kn (tens X lo j)) c.1 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have h30 : 2 ^ lo ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2p := Nat.two_pow_pos lo
  have hE1 := extra_one H hk hc (o := 8 * 0) (n := 8) (by decide) (by omega)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 lo, BitVec.ofNat 64 mu, n.1, BitVec.ofNat 64 (2 ^ lo), off c.1 (8 * 0), x12]
  have hA : WideAt m0 recFrame [(off c.1 (8 * 0), 8)] qaU g := rfl
  have w296' : FrWord m0 296 (off c.1 (8 * 0)).toNat st.data := (off0 c.1).symm ▸ w296
  have ax : BinOp.apply .add .W64 (BitVec.ofNat 64 8) x12 = off x12 8 := by rw [← off0 x12, add8, off_off]
  -- The first entry.
  have key : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (qaU.envAt k g st.data) k st' → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S ([(0, 208, 216), (0, 312, 320)] ++ [(0 + 1, 0, 8)]) = true → hasWord qaU lf.S 1 0 (.lit 1) = true →
      Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own1 recFrame σ' lines' own [(16, 32), (96, 112), (200, 208), (304, 312)] st'.data ∧ Has (2 ^ 0) (pushed X (fun _ ↦ 0) 0 0) c.1 st'.data := fun hl h1 h2 h3 ↦ by
    obtain ⟨hm, h3'⟩ := put_leaf H hAr hS hk hA hE1 hsub hl h1 hc hc1 (i := 0) rfl (by omega) (lim := [(0, 208, 216), (0, 312, 320)]) rfl h2
    have hw := wide_word hA hl (i := 0) (o := 0) h3 rfl
    rw [BitVec.add_zero, show ((Sym.lit 1).eval (qaU.envAt k g st.data)).toNat = 1 from nat64 (by decide)] at hw
    exact ⟨hm.norm (by decide), has_put H hk hc (n := 0) (n' := 1) (w := 0) (F := fun _ ↦ 0) (by omega) h3' (fun _ _ h ↦ h) (by decide) hw (fun j hj ↦ absurd hj (Nat.not_lt_zero j)) (fun i hi hne ↦ by omega) rfl⟩
  refine seg_walk H hS hp hk qwU hA hE1 hpc (by seg_regs qaU) (by seg_words qaU [List.nil_append] [word_nat w552, word_nat w160, word_nat w288, w296']) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    ⟨trivial, trivial, trivial, rfl, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl _ ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, (ofInt0 _).symm⟩
  · exact absurd (hl.2.1.1.symm.trans (no_above (x := lo) (y := mu) rfl rfl hlo (by omega))) (by decide)
  · -- No factor.
    obtain ⟨h1, h2⟩ := key hl rfl (by decide +kernel) (by decide +kernel)
    have h0 := (is_eq hl.2.1.1).mpr rfl
    have h0 : BitVec.ofNat 64 lo = BitVec.ofNat 64 0 := (and_same _).symm.trans h0
    obtain rfl : lo = 0 := by have := congrArg BitVec.toNat h0; rwa [nat64 (by omega), nat64 (by decide)] at this
    let g2 := gv s1.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, x12, BitVec.ofNat 64 i, off c.1 (8 * 0)]
    have hA2 : WideAt m0 recFrame [] qaXo g2 := rfl
    have a12 : reg s1.data .r12 = x12 := hl.1.regs .r12 (.var 23) rfl
    have a15 : reg s1.data .r15 = BitVec.ofNat 64 i := (hl.1.regs .r15 (.reg .r15) rfl).trans r15
    have aax : reg s1.data .rax = off c.1 (8 * 0) := hl.1.regs .rax (.var 22) rfl
    refine seg_walk H hS hp h1.kept qwXo hA2 (extra_nil _) hl.2.2 (by seg_regs qaXo) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ hr1 ⟨fun s2 hl2 hr2 ↦ ?_, trivial⟩
    obtain ⟨hm2, -⟩ := seg_leaf H hAr hS h1.kept hA2 (extra_nil _) (fun _ h ↦ h) hl2 (own1 := own) (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    refine cont s2 ((h1.trans_keep (hm2.less hsub)).norm (by decide)) hl2.2.2 (hl2.1.regs .rcx (.lit 0) rfl) (hl2.1.regs .r15 (.var 20) rfl) ((hl2.1.regs .rax (.var 21) rfl).trans (off0 _)) (hl2.1.regs .rbx (.lit 8) rfl)
      ((hl2.1.regs .r8 (.bin .add .W64 (.var 20) (.lit 1)) rfl).trans (ProverAsm.Commit.X64.Keep.add_nat _ _)) ((hl2.1.regs .r12 (.bin .add .W64 (.lit 8) (.var 19)) rfl).trans ax) (fun j hj ↦ ?_) hr2
    refine ((h2.same fun y hy ↦ hm2.same _ hc _ (inRange_lt' (by omega))) j hj).trans ?_
    rw [pushed, ite_eq_right (Nat.not_lt_zero j)]
    rfl
  · -- The factors.
    obtain ⟨h1, h2⟩ := key hl rfl (by decide +kernel) (by decide +kernel)
    have hlo0 : lo ≠ 0 := fun h ↦ by
      have hz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 lo) (BitVec.ofNat 64 lo)) (BitVec.ofNat 64 0) = false := hl.2.1.1
      rw [and_same, h] at hz
      exact absurd hz (by decide)
    have up : ∀ {o v : Nat}, FrWord m0 o v st.data → clear [(16, 32), (96, 112), (200, 208), (304, 312)] o = true → o + 8 ≤ frN → FrWord m0 o v s1.data := fun h1' h2' h3' ↦ h1.word h1' h2' h3'
    have a200 : FrWord m0 200 x12.toNat s1.data := wide_fr hA hl (o := 200) (v := .var 23) (by decide +kernel)
    refine low_loop hp hE hI htb hS hc hc1 hn hlo hmu hnn hcc (X := X) (up w48 (by decide) (by decide)) (up w56 (by decide) (by decide)) (up w288 (by decide) (by decide)) (up w296 (by decide) (by decide))
      (hX.same fun y hy ↦ h1.same _ hn _ (inRange_lt' (by omega))) (x15 := BitVec.ofNat 64 i) (fun s2 hM2 hpc2 bax bbx b15 hH2 hr2 ↦ ?_) lo 0 (by omega) (by omega) ((Mid.start h1.kept).less hsub |>.norm (by decide)) hl.2.2 hr1
      ((hl.1.regs .r13 (.var 20) rfl).trans (off0 _).symm) (hl.1.regs .rbx (.lit 1) rfl) ((hl.1.regs .r12 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 18) (.lit 8))) rfl).trans ?_) ((hl.1.regs .rax (.var 22) rfl).trans (off0 _))
      ((hl.1.regs .r15 (.reg .r15) rfl).trans r15) h2
    swap
    · show BinOp.apply .add .W64 n.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 lo) (BitVec.ofNat 64 8)) = _
      rw [mulN, addP, Nat.mul_comm]
    have b200 := hM2.word a200 (by decide) (by decide)
    have b296 := hM2.word (up w296 (by decide) (by decide)) (by decide) (by decide)
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (2 ^ lo), x12, BitVec.ofNat 64 i, c.1]
    have hA2 : WideAt m0 recFrame [] qaX g2 := rfl
    refine seg_walk H hS hp hM2.kept qwX hA2 (extra_nil _) hpc2 (by seg_regs qaX) (by seg_words qaX [List.nil_append] [b200, b296]) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ hr2 ⟨fun s3 hl3 hr3 ↦ ?_, trivial⟩
    obtain ⟨hm3, -⟩ := seg_leaf H hAr hS hM2.kept hA2 (extra_nil _) (fun _ h ↦ h) hl3 (own1 := own) (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    refine cont s3 ((h1.trans_keep (hM2.trans_keep (hm3.less hsub))).norm (by decide)) hl3.2.2 (hl3.1.regs .rcx (.lit 0) rfl) (hl3.1.regs .r15 (.var 20) rfl) (hl3.1.regs .rax (.var 21) rfl) ((hl3.1.regs .rbx (.bin .shl .W64 (.var 18) (.lit 3)) rfl).trans ?_)
      ((hl3.1.regs .r8 (.bin .add .W64 (.var 20) (.lit 1)) rfl).trans (ProverAsm.Commit.X64.Keep.add_nat _ _)) ((hl3.1.regs .r12 (.bin .add .W64 (.lit 8) (.var 19)) rfl).trans ax) (hH2.same fun y hy ↦ hm3.same _ hc _ (inRange_lt' (by omega))) hr3
    exact (shl_nat _ (n := 3) (by decide)).trans (congrArg _ (Nat.mul_comm _ _))
  · have hz : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (2 ^ lo)) (BitVec.ofNat 64 0)) = false := hl.2.1.1
    have := (ne_dec (by omega) (by decide) hz).mpr rfl
    omega

set_option maxHeartbeats 1600000 in
/-- **The copy of the low tensor** `G` of query `i` from the block `c` into column `i` of the block `l`, whose rows have `p` words. -/
theorem copy_loop (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S)
    {c l : BitVec 64 × Nat} (hc : c ∈ own1) (hl0 : l ∈ own) (hl1 : l ∉ own1) {q p i : Nat} (hcc : 8 * q ≤ c.2) (hll : l.2 = 8 * (p * q)) (hip : i < p) (hpq : p * q < 2 ^ 60) (hp64 : p < 2 ^ 60) {F G : Nat → Nat}
    (w456 : FrWord m0 456 p m1) (w272 : FrWord m0 272 (p * q) m1) (w264 : FrWord m0 264 l.1.toNat m1) (hG : Has q G c.1 m1) {x8 x12 : BitVec 64} {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [] st'.data → st'.pc = Host.addrOf (k + 5369) → reg st'.data .r8 = x8 → reg st'.data .r12 = x12 →
      Has (p * q) (colF p i F G q) l.1 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u j : Nat), j + u = q → 0 < u → ∀ {st : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [] st.data → st.pc = Host.addrOf (k + 5356) → Reaches s0 st →
      reg st.data .rcx = BitVec.ofNat 64 j → reg st.data .r15 = BitVec.ofNat 64 i → reg st.data .rax = c.1 → reg st.data .rbx = BitVec.ofNat 64 (8 * u) → reg st.data .r8 = x8 → reg st.data .r12 = x12 →
      Has (p * q) (colF p i F G j) l.1 st.data → Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  intro u
  induction u with
  | zero => intro j _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    intro j hju _ st hM hpc hr rcx r15 rax rbx r8 r12 hH
    have hk := hM.kept
    have hqp : q ≤ p * q := Nat.le_mul_of_pos_left q (by omega)
    have hjp : i + p * j < p * q := by
      have h1 : p * (j + 1) ≤ p * q := Nat.mul_le_mul_left p (by omega)
      rw [Nat.mul_succ] at h1
      omega
    have hE1 := extra_one H hk (hM.sub _ hc) (o := 8 * j) (n := 8) (by decide) (by omega)
    have hE2 := extra_one H hk hl0 (o := 8 * (i + p * j)) (n := 8) (by decide) (by omega)
    have hEx := hE1.cons hE2 fun r' hr' ↦ by
      obtain rfl := List.mem_singleton.mp hr'
      exact parts_apart H hk (hM.sub _ hc) hl0 (fun h ↦ hl1 (h ▸ hc)) (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) (by omega) (by omega)
    have hGj : G j < 2 ^ 64 := by rw [← hG j (by omega)]; exact wordOf_lt _ _
    let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 j, BitVec.ofNat 64 i, c.1, BitVec.ofNat 64 (8 * (u + 1)), BitVec.ofNat 64 p, BitVec.ofNat 64 (p * q), l.1, off c.1 (8 * j), off l.1 (8 * (i + p * j)), BitVec.ofNat 64 (G j)]
    have hA : WideAt m0 recFrame [(off c.1 (8 * j), 8), (off l.1 (8 * (i + p * j)), 8)] qaY g := rfl
    have hGw : WordAt st.data.dmem (off c.1 (8 * j) + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 (G j)).toNat := by
      have h := word_self (hE1.map _ List.mem_cons_self).1
      have e : wordOf st.data.dmem (off c.1 (8 * j)) 8 = G j := (hG.same fun y hy ↦ hM.same _ hc _ (inRange_lt' (by omega))) j (by omega)
      rw [e] at h
      rwa [BitVec.add_zero]
    have ei : BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BinOp.apply .mul .W64 (BitVec.ofNat 64 p) (BitVec.ofNat 64 j)) = BitVec.ofNat 64 (i + p * j) := by rw [mulN, ProverAsm.Commit.X64.Keep.add_nat]
    have leaf : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (qaY.envAt k g st.data) k st' → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S ([] ++ [(1 + 1, 0, 8)]) = true → hasWord qaY lf.S 2 0 (.var 27) = true →
        Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [] st'.data ∧ Has (p * q) (colF p i F G (j + 1)) l.1 st'.data := fun hl h1 h2 h3 ↦ by
      obtain ⟨hm, h3'⟩ := put_leaf H hAr hS hk hA hEx hM.sub hl h1 hl0 hl1 (i := 1) rfl (by omega) (lim := []) rfl h2
      have hw := wide_word hA hl (i := 1) (o := 0) h3 rfl
      rw [BitVec.add_zero, show ((Sym.var 27).eval (qaY.envAt k g st.data)).toNat = G j from nat64 hGj] at hw
      have hdm : (i + p * j) % p = i ∧ (i + p * j) / p = j := ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip], by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hip, Nat.zero_add]⟩
      refine ⟨(hM.trans_keep hm).norm (by decide), has_put H hk hl0 (w := i + p * j) (by omega) h3' (fun _ _ h ↦ h) hjp hw hH (fun x hx hne ↦ ⟨hx, ?_⟩) ?_⟩
      · unfold colF
        by_cases h : x % p = i ∧ x / p < j
        · rw [ite_eq_left h, ite_eq_left ⟨h.1, by omega⟩]
        · rw [ite_eq_right h, ite_eq_right fun h' ↦ ?_]
          have hxj : x / p = j := by
            have := h'.2
            have : ¬ x / p < j := fun h3 ↦ h ⟨h'.1, h3⟩
            omega
          have := Nat.mod_add_div x p
          rw [h'.1, hxj] at this
          exact hne this.symm
      · rw [colF, ite_eq_left ⟨hdm.1, by rw [hdm.2]; omega⟩, hdm.2]
    refine seg_walk H hS hp hk qwY hA hEx hpc (by seg_regs qaY) (by seg_words qaY [List.nil_append] [word_nat (hM.word w456 (by decide) (by decide)), word_nat (hM.word w272 (by decide) (by decide)), hM.word w264 (by decide) (by decide), hGw])
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p' hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
    · simp only [qaY, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · refine ⟨0, _, rfl, rfl, ?_⟩
        show BinOp.apply .add .W64 c.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8)) = off c.1 (8 * j) + BitVec.ofInt 64 0
        rw [mulN, addP, ofInt0, Nat.mul_comm]
      · refine ⟨1, _, rfl, rfl, ?_⟩
        show BinOp.apply .add .W64 l.1 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BinOp.apply .mul .W64 (BitVec.ofNat 64 p) (BitVec.ofNat 64 j))) (BitVec.ofNat 64 8)) = off l.1 (8 * (i + p * j)) + BitVec.ofInt 64 0
        rw [ei, mulN, addP, ofInt0, Nat.mul_comm]
    · have hz : (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BinOp.apply .mul .W64 (BitVec.ofNat 64 p) (BitVec.ofNat 64 j))) (BitVec.ofNat 64 (p * q))) = true := hl.2.1.1
      rw [ei, (ult_dec (by omega) (by omega) rfl).mp hjp] at hz
      cases hz
    · obtain ⟨h1, h2⟩ := leaf hl rfl (by decide +kernel) (by decide +kernel)
      have hz : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (BitVec.ofNat 64 (8 * (u + 1)))) (BitVec.ofNat 64 0)) = true := hl.2.1.1
      rw [down8] at hz
      have hu : u ≠ 0 := by rintro rfl; exact absurd hz (by decide)
      exact ih (j + 1) (by omega) (by omega) h1 hl.2.2 hr1 ((hl.1.regs .rcx (.bin .add .W64 (.var 18) (.lit 1)) rfl).trans (ProverAsm.Commit.X64.Keep.add_nat _ _)) (hl.1.regs .r15 (.var 19) rfl) (hl.1.regs .rax (.var 20) rfl)
        ((hl.1.regs .rbx (.bin .add .W64 (.lit 18446744073709551608) (.var 21)) rfl).trans (down8 u)) ((hl.1.regs .r8 (.reg .r8) rfl).trans r8) ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) h2
    · obtain ⟨h1, h2⟩ := leaf hl rfl (by decide +kernel) (by decide +kernel)
      have hz : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (BitVec.ofNat 64 (8 * (u + 1)))) (BitVec.ofNat 64 0)) = false := hl.2.1.1
      rw [down8] at hz
      have hu : 8 * u = 0 := (ne_dec (by omega) (by decide) hz).mpr rfl
      obtain rfl : j + 1 = q := by omega
      exact cont s1 h1 hl.2.2 ((hl.1.regs .r8 (.reg .r8) rfl).trans r8) ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) h2 hr1

set_option maxHeartbeats 1600000 in
/-- **The high tensor of a query**, behind the first `B` words of the block `c`; `n` is the block of the values `X`. -/
theorem high_tens (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (hsub : ∀ x ∈ own1, x ∈ own) {n c : BitVec 64 × Nat} (hc : c ∈ own) (hc1 : c ∉ own1) (hn : n ∈ own1) {lo mu i B cap : Nat} (hlo : lo < mu) (hmu : mu < 31) (hnn : n.2 = 8 * mu) (hcc : 8 * cap ≤ c.2)
    (hcap : cap < 2 ^ 60) (hB : B + 2 ^ (mu - lo) ≤ cap) {X : Nat → K} {O : Nat → Nat} (hi : i < 2 ^ 60) (w48 : FrWord m0 48 27 st.data) (w56 : FrWord m0 56 0 st.data) (w72 : FrWord m0 72 n.1.toNat st.data) (w136 : FrWord m0 136 cap st.data)
    (w144 : FrWord m0 144 c.1.toNat st.data) (w152 : FrWord m0 152 B st.data) (w160 : FrWord m0 160 mu st.data) (w552 : FrWord m0 552 lo st.data) (hX : Has mu (fun j ↦ kn (X j)) n.1 st.data) (hO : Has B O c.1 st.data) {x12 : BitVec 64}
    (r8 : reg st.data .r8 = BitVec.ofNat 64 (i + 1)) (r12 : reg st.data .r12 = x12) (hpc : st.pc = Host.addrOf (k + 5369)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own1 recFrame σ' lines' own [(16, 32), (96, 112), (152, 160), (200, 208), (216, 224)] st'.data → st'.pc = Host.addrOf (k + 5194) → FrWord m0 152 (B + 2 ^ (mu - lo)) st'.data →
      FrWord m0 200 x12.toNat st'.data → FrWord m0 216 (i + 1) st'.data → Has (B + 2 ^ (mu - lo)) (pushed (fun j ↦ X (lo + j)) O B (mu - lo)) c.1 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have h2p := Nat.two_pow_pos (mu - lo)
  have hE1 := extra_one H hk hc (o := 8 * B) (n := 8) (by decide) (by omega)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (i + 1), x12, BitVec.ofNat 64 lo, BitVec.ofNat 64 mu, BitVec.ofNat 64 B, BitVec.ofNat 64 cap, c.1, n.1, 0, off c.1 (8 * B)]
  have hA : WideAt m0 recFrame [(off c.1 (8 * B), 8)] qaZ g := rfl
  refine seg_walk H hS hp hk qwZ hA hE1 hpc (by seg_regs qaZ) (by seg_words qaZ [List.nil_append] [word_nat w552, word_nat w160, word_nat w152, word_nat w136, w144, w72]) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    ⟨trivial, trivial, trivial, rfl, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl _ ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hp'
    refine ⟨0, _, rfl, rfl, ?_⟩
    show BinOp.apply .add .W64 c.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 B) (BitVec.ofNat 64 8)) = off c.1 (8 * B) + BitVec.ofInt 64 0
    rw [mulN, addP, ofInt0, Nat.mul_comm]
  · exact absurd ((ult_dec (by omega) (by omega) hl.2.1.1).mpr rfl) (by omega)
  · exact absurd ((eq_dec (by omega) (by omega) hl.2.1.1).mpr rfl) (by omega)
  · obtain ⟨hm, h3'⟩ := put_leaf H hAr hS hk hA hE1 hsub hl rfl hc hc1 (i := 0) rfl (by omega) (lim := [(0, 160, 168), (0, 208, 216), (0, 224, 232)]) rfl (by decide +kernel)
    have hw := wide_word hA hl (i := 0) (o := 0) (v := .lit 1) (by decide +kernel) rfl
    rw [BitVec.add_zero, show ((Sym.lit 1).eval (qaZ.envAt k g st.data)).toNat = 1 from nat64 (by decide)] at hw
    have eB : BinOp.apply .add .W64 (BitVec.ofNat 64 B) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (B + 1) := ProverAsm.Commit.X64.Keep.add_nat _ _
    have f152 := wide_fr hA hl (o := 152) (v := .bin .add .W64 (.var 22) (.lit 1)) (by decide +kernel)
    have f200 : FrWord m0 200 x12.toNat s1.data := wide_fr hA hl (o := 200) (v := .var 19) (by decide +kernel)
    have f216 := wide_fr hA hl (o := 216) (v := .var 18) (by decide +kernel)
    rw [show ((Sym.var 18).eval (qaZ.envAt k g st.data)).toNat = i + 1 from nat64 (by omega)] at f216
    have h1 : Has (B + 2 ^ 0) (pushed (fun j ↦ X (lo + j)) O B 0) c.1 s1.data := has_put H hk hc (w := B) (by omega) h3' (fun _ _ h ↦ h) (by omega) hw hO (fun j hj hne ↦ ⟨by omega, by rw [pushed, ite_eq_left (by omega)]⟩)
      (by rw [pushed, ite_eq_right (Nat.lt_irrefl B)]; rfl)
    have up : ∀ {o v : Nat}, FrWord m0 o v st.data → clear (frOf ([(0, 160, 168), (0, 208, 216), (0, 224, 232)] ++ [(0 + 1, 0, 8)])) o = true → o + 8 ≤ frN → FrWord m0 o v s1.data := fun h1' h2' h3' ↦ hm.word h1' h2' h3'
    refine high_loop hp hE hI htb hS hc hc1 hn (lo := lo) (h := mu - lo) (by omega) hmu hnn hcc hcap hB (X := X) (up w48 (by decide) (by decide)) (up w56 (by decide) (by decide)) (up w136 (by decide) (by decide)) (up w144 (by decide) (by decide))
      (hX.same fun y hy ↦ hm.same _ hn _ (inRange_lt' (by omega))) (fun s2 hM2 hpc2 b152 hH2 hr2 ↦ ?_) (mu - lo) 0 (by omega) (by omega) ((Mid.start hm.kept).less hsub |>.norm (by decide)) hl.2.2 hr1
      ((hl.1.regs .r12 (.bin .add .W64 (.var 25) (.bin .mul .W64 (.var 20) (.lit 8))) rfl).trans ?_) ((hl.1.regs .rbp (.bin .add .W64 (.var 22) (.lit 1)) rfl).trans eB) (hl.1.regs .r15 (.var 22) rfl)
      ((hl.1.regs .r13 (.bin .add .W64 (.bin .add .W64 (.var 25) (.bin .mul .W64 (.var 20) (.lit 8))) (.bin .mul .W64 (.bin .sub .W64 (.var 21) (.var 20)) (.lit 8))) rfl).trans ?_) (hl.1.regs .rax (.var 24) rfl) h1
    · exact cont s2 ((hm.trans_keep hM2).norm (by decide)) hpc2 b152 (hM2.word f200 (by decide) (by decide)) (hM2.word f216 (by decide) (by decide)) hH2 hr2
    · show BinOp.apply .add .W64 n.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 lo) (BitVec.ofNat 64 8)) = _
      rw [mulN, addP, Nat.mul_comm]
      rfl
    · show BinOp.apply .add .W64 (BinOp.apply .add .W64 n.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 lo) (BitVec.ofNat 64 8))) (BinOp.apply .mul .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 mu) (BitVec.ofNat 64 lo)) (BitVec.ofNat 64 8)) = _
      rw [ProverAsm.Commit.X64.Keep.sub_nat (by omega) (by omega), mulN, mulN, addP, addP, off_off]
      exact congrArg _ (by omega)
  · have hz : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 B) (BitVec.ofNat 64 cap)) = false := hl.2.1.1
    have := (ne_dec (by omega) (by omega) hz).mpr rfl
    omega

#guard_axioms low_tens
#guard_axioms copy_loop
#guard_axioms high_tens

end

end ProverAsm.Whir.Rec.Weights
