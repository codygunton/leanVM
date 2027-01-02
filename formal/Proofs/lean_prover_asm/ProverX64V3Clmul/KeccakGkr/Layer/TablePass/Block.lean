module

public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Start
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure1
public meta import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Layer::table`'s pass closure: a block's address (x86-64)

`Witness::layer`, inlined (123 to 177): the block `r / 2 + g` of the task's round is in the first extent that ends after it, or in the padding (`src_go`). Its panics are refuted as the
witness has the block (`HasBlock`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0 at0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)
open ProverX64V3Clmul.Pool.GPowers (wordAt_of_bytesAt)

@[expose] public section

/-- The round of the task `t`. -/
def roundOf (x : Cx) (W : TableModel) (t : Nat) : Nat := W.rounds.getD (x.M.seg t) 0

/-- **Before the block's search**: its round in RCX, its number in RDX. -/
structure LayerSt [Kraken.Labels] (x : Cx) (W : TableModel) (T : TableEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t g : Nat) (m : MachineData) : Prop extends InBlk x T a v t g m where
  rcx : reg m .rcx = BitVec.ofNat 64 (roundOf x W t)
  rdx : reg m .rdx = BitVec.ofNat 64 (x.M.r0 t / 2 + g)

/-- **In the search**, extent `i` next. -/
structure SrchSt [Kraken.Labels] (x : Cx) (W : TableModel) (T : TableEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t g i : Nat) (m : MachineData) : Prop extends
    LayerSt x W T a v t g m where
  rax : reg m .rax = W.V.extsPtr + BitVec.ofNat 64 (40 * i) + BitVec.ofInt 64 (-40)
  rsi : reg m .rsi = BitVec.ofNat 64 (40 * (W.V.exts.length - i))

/-- **The block found**: its address in R13, its words in memory. -/
structure SrcSt [Kraken.Labels] (x : Cx) (W : TableModel) (T : TableEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t g : Nat) (m : MachineData) : Prop extends InBlk x T a v t g m where
  src : ∀ w < 12800, WordAt m.dmem (reg m .r13 + BitVec.ofNat 64 (8 * w)) 8 (WitLayer.blocksOf W.V (roundOf x W t) (x.M.r0 t / 2 + g) w).toNat
  rg : Rg x (some a) (.fix, reg m .r13, 102400)

/-- The block's place in the found extent, and in the padding, as the code computes them. -/
def offT : Sym := .bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 1 32 8) (.reg .rcx)) (.bin .sub .W64 (.reg .rdx) (.load 1 24 8))) (.lit 12800)
def padT : Sym := .bin .mul .W64 (.bin .mul .W64 (.reg .rcx) (.load 1 56 8)) (.lit 12800)

end

sym_walk w123 := run ProverSumsClosure1.code claimJt cuts 123 s123
sym_walk w140 := run ProverSumsClosure1.code claimJt cuts 140 s140
sym_walk w164 := run ProverSumsClosure1.code claimJt cuts 164 s164

public section

section
variable [Kraken.Labels] {x : Cx} {P : PassModel} {W : TableModel} {T : TableEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64}
  {v : Fin 8 → ℕ → ℕ} {t g : Nat}

theorem InBlk.still (hx : TOk x P W T slots dst) (ht : t < x.c.stop) (hg : 2 * g < x.M.n t) {m m' : MachineData} (h : InBlk x T a v t g m) {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {ret : BitVec 64} (hwf : (wenv m ((x.B, x.F) :: rs) ro ret).WFRo) {S : SState} (hm : Match (wenv m ((x.B, x.F) :: rs) ro ret) S m')
    (hl : writesWithin S [] = true) {L : List Reg64} (hL : bodyOk S (.rbx :: .r14 :: L) = true) : InBlk x T a v t g m' ∧ ∀ r ∈ L, reg m' r = reg m r := by
  obtain ⟨h1, q, h2⟩ := h.toAt.still hx (Nat.le_of_lt ht) hwf hm hl hL
  exact ⟨⟨h1, h.buf.agree hx.toOk (by have := (hx.task ht).2.2.1; omega) fun q' _ ↦ q q', (h2 _ (by simp)).trans h.rbx, (h2 _ (by simp)).trans h.r14⟩,
    fun r hr ↦ h2 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))⟩

theorem TOk.witAt (hx : TOk x P W T slots dst) : WitLayer.WitAt T.wit W.V x.e := hx.inv.2.2.2.2.2.2.2.2.2.2.1

theorem TOk.wit_rd (hx : TOk x P W T slots dst) {q : BitVec 64} (h : WitLayer.WitFp T.wit W.V q) : PassRd x.E x.R x.WRd q :=
  hx.wr_rd (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))

omit [Kraken.Labels] in
theorem kwn {d : DataMem} {p : BitVec 64} {n : Nat} (h : KeccakF.WordAt d p (BitVec.ofNat 64 n)) (hn : n < 2 ^ 64) : WordAt d p 8 n := by
  have := wordAt_of_bytesAt h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this

/-- The witness's words. -/
theorem TOk.witR (hx : TOk x P W T slots dst) : FixR x T.wit 88 [(8, W.V.extsPtr.toNat), (16, W.V.exts.length), (80, W.V.written)] := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, -⟩ := hx.witAt
  exact hx.toOk.fixR (by decide) h2 (fun _ h ↦ hx.wit_rd (.inl h)) (by simp) ⟨wordAt_of_bytesAt h3, kwn h4 (by omega), kwn h5 h6, trivial⟩

/-- The round's word. -/
theorem TOk.roundR (hx : TOk x P W T slots dst) {s : Nat} (hs : s < W.rounds.length) : FixR x (T.rounds + BitVec.ofNat 64 (8 * s)) 8 [(0, W.rounds.getD s 0)] := by
  have hn := hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs' : 8 * s + 8 ≤ 8 * W.rounds.length := by omega
  unfold NoWrap at hn
  have hv : (T.rounds + BitVec.ofNat 64 (8 * s)).toNat = T.rounds.toNat + 8 * s := toNat_add_ofNat _ _ (by omega)
  refine hx.toOk.fixR (by decide) (by unfold NoWrap; omega) (fun q h ↦ hx.wr_rd (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))) (by simp)
    ⟨at0 (hx.inv.2.2.2.2.2.2.2.2.1 s hs), trivial⟩
  rw [Sym.inRange_iff (by omega), hv] at h
  rw [Sym.inRange_iff hn]
  omega

/-- An extent's words. -/
theorem TOk.extR (hx : TOk x P W T slots dst) {i : Nat} (hi : i < W.V.exts.length) : FixR x (W.V.extsPtr + BitVec.ofNat 64 (40 * i)) 40
    [(8, W.V.exts[i].ptr.toNat), (16, W.V.exts[i].len), (24, W.V.exts[i].first), (32, W.V.exts[i].count)] := by
  obtain ⟨-, -, -, -, -, -, h7, h8, -, h10, -⟩ := hx.witAt
  obtain ⟨⟨e1, e2, e3, e4⟩, o1, o2, -⟩ := h10 i hi
  unfold NoWrap at h8
  have hn : (W.V.extsPtr + BitVec.ofNat 64 (40 * i)).toNat = W.V.extsPtr.toNat + 40 * i := toNat_add_ofNat _ _ (by omega)
  refine hx.toOk.fixR (by decide) (by unfold NoWrap; omega) (fun q h ↦ hx.wit_rd (.inr (.inl ?_))) (by simp)
    ⟨wordAt_of_bytesAt e1, kwn e2 (by omega), kwn e3 (by omega), kwn e4 (by omega), trivial⟩
  rw [Sym.inRange_iff (by omega), hn] at h
  rw [Sym.inRange_iff h8]
  omega

/-- The padding's words. -/
theorem TOk.padR (hx : TOk x P W T slots dst) {e : WitLayer.Ext} (he : W.V.pad = some e) :
    ∃ c : BitVec 64, c ≠ WitLayer.noneCap ∧ FixR x T.wit 88 [(24, c.toNat), (32, e.ptr.toNat), (40, e.len), (48, e.first), (56, e.count)] := by
  obtain ⟨-, h2, -, -, -, -, -, -, -, -, h11⟩ := hx.witAt
  rw [he] at h11
  obtain ⟨⟨c, hc, c1⟩, ⟨e1, e2, e3, e4⟩, o1, o2, -⟩ := h11
  rw [add_off] at e1 e2 e3 e4
  exact ⟨c, hc, hx.toOk.fixR (by decide) h2 (fun _ h ↦ hx.wit_rd (.inl h)) (by simp)
    ⟨wordAt_of_bytesAt c1, wordAt_of_bytesAt e1, kwn e2 (by omega), kwn e3 (by omega), kwn e4 (by omega), trivial⟩⟩

theorem TOk.extOk (hx : TOk x P W T slots dst) {e : WitLayer.Ext} (he : e ∈ W.V.exts ++ W.V.pad.toList) : WitLayer.ExtOk x.e e := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, h11⟩ := hx.witAt
  rcases List.mem_append.1 he with he | he
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact (h10 i hi).2
  · rw [Option.mem_toList] at he
    rw [he] at h11
    exact h11.2.2

/-- **A block of an extent**, in the claim's memory. -/
theorem TOk.blockAt (hx : TOk x P W T slots dst) {e : WitLayer.Ext} (he : e ∈ W.V.exts ++ W.V.pad.toList) {off : BitVec 64} (ho : off.toNat + 12800 ≤ e.len) {d : DataMem}
    {l : List (Nat × BitVec 64)} (h : Mem x (some a) l d) : (∀ w < 12800, WordAt d (e.ptr + off <<< 3 + BitVec.ofNat 64 (8 * w)) 8 (e.dat (off.toNat + w)).toNat) ∧
      Rg x (some a) (.fix, e.ptr + off <<< 3, 102400) := by
  obtain ⟨b1, b2, b3⟩ := WitLayer.block_at (hx.extOk he) (off := off) ho
  have rd : ∀ i < 102400, PassRd x.E x.R x.WRd (e.ptr + off <<< 3 + BitVec.ofNat 64 i) := fun i hi ↦ hx.wit_rd (.inr (.inr ⟨e, he, b3 i hi⟩))
  exact ⟨fun w hw ↦ h.rd hx.toOk (b1 w hw) fun i hi ↦ by rw [add_off]; exact rd _ (by omega), rdR (by decide) b2 rd⟩

end

section
variable [Kraken.Labels] {E : Env} {len off : Sym}

/-- **The bounds' checks of a block** that is there pass. -/
theorem bounds_pass {n o : Nat} (hl : (len.eval E).toNat = n) (ho : (off.eval E).toNat = o) (h : o + 12800 ≤ n) :
    (SBool.cmp .ult .W64 len off).eval E = false ∧ (SBool.or (.cmp .ult .W64 (.bin .sub .W64 len off) (.lit 12799)) (.cmp .eq .W64 (.bin .sub .W64 len off) (.lit 12799))).eval E = false := by
  have hn : n < 2 ^ 64 := hl ▸ BitVec.isLt _
  simp only [cv_ult, cv_eq, cv_or, tn_sub, tn_lit, hl, ho, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.reduceMod]
  omega

end

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : TableModel} {T : TableEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t g : Nat}

/-- **The search of the extents**, from extent `i`: the block is in extent `j`, the first that ends after it. -/
theorem srch_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) (hg : 2 * g < x.M.n t) {j : Nat}
    (hj : j < W.V.exts.length) (h1 : x.M.r0 t / 2 + g < W.V.exts[j].first + W.V.exts[j].count)
    (h2 : ∀ i (hi : i < j), ¬ x.M.r0 t / 2 + g < (W.V.exts[i]'(by omega)).first + (W.V.exts[i]'(by omega)).count)
    (ho : (WitLayer.offOf W.V.exts[j] (roundOf x W t) (x.M.r0 t / 2 + g)).toNat + 12800 ≤ W.V.exts[j].len)
    (hv : ∀ w, WitLayer.blocksOf W.V (roundOf x W t) (x.M.r0 t / 2 + g) w = W.V.exts[j].dat ((WitLayer.offOf W.V.exts[j] (roundOf x W t) (x.M.r0 t / 2 + g)).toNat + w)) :
    ∀ n i : Nat, i + n = j → ∀ {st : MachineState}, st.pc = Host.addrOf (k + 140) → SrchSt x W T a v t g i st.data →
      Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 177) ∧ SrcSt x W T a v t g s.data) st := by
  have hlen : 40 * W.V.exts.length < 2 ^ 64 := hx.witAt.2.2.2.2.2.2.1
  have hr0 : x.M.r0 t < 2 ^ 64 := (hx.task ht).2.2.2.2.1
  have hnt : x.M.n t ≤ 4 := by have := (hx.task ht).1; omega
  have hlast : x.M.r0 t / 2 + g < 2 ^ 64 := by omega
  have step : ∀ (i : Nat) (hi : i ≤ j) {st : MachineState}, st.pc = Host.addrOf (k + 140) → SrchSt x W T a v t g i st.data →
      Eventually (x.tr bs) (fun s ↦ i < j ∧ s.pc = Host.addrOf (k + 140) ∧ SrchSt x W T a v t g (i + 1) s.data ∨ s.pc = Host.addrOf (k + 177) ∧ SrcSt x W T a v t g s.data) st := by
    intro i hi st hpc h
    have hil : i < W.V.exts.length := by omega
    obtain ⟨RE, eE⟩ := hx.extR hil (some a)
    obtain ⟨w1, w2, w3, w4, -⟩ := eE _ _ h.body.mem
    have hok := hx.extOk (List.mem_append_left _ (List.getElem_mem hil))
    have ok1 := hok.1
    have ok2 := hok.2.1
    have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F), (W.V.extsPtr + BitVec.ofNat 64 (40 * i), 40)] [1] :=
      h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, W.V.extsPtr + BitVec.ofNat 64 (40 * i), 40)]) ⟨hx.toOk.locR, RE, trivial⟩ rfl
    have hm : Match (wenv st.data [(x.B, x.F), (W.V.extsPtr + BitVec.ofNat 64 (40 * i), 40)] [1] 0) s140 st.data := by
      refine match_ofMachine_ro ⟨hx.hF.symm, rfl, trivial⟩ ⟨h.rsp, trivial⟩ trivial trivial ⟨h.rax, ?_, trivial⟩
      show BitVec.ofNat 64 40 + reg st.data .rax = W.V.extsPtr + BitVec.ofNat 64 (40 * i) + BitVec.ofInt 64 0
      rw [h.rax]
      generalize W.V.extsPtr + BitVec.ofNat 64 (40 * i) = y
      rw [BitVec.add_comm, BitVec.add_assoc]; rfl
    generalize hE : wenv st.data [(x.B, x.F), (W.V.extsPtr + BitVec.ofNat 64 (40 * i), 40)] [1] 0 = E at hm
    have nL : ((Sym.load 1 16 8).eval E).toNat = W.V.exts[i].len := hE ▸ loadN rfl w2
    have nF : ((Sym.load 1 24 8).eval E).toNat = W.V.exts[i].first := hE ▸ loadN rfl w3
    have nC : ((Sym.load 1 32 8).eval E).toNat = W.V.exts[i].count := hE ▸ loadN rfl w4
    have nD : ((Sym.reg .rdx).eval E).toNat = x.M.r0 t / 2 + g := hE ▸ (congrArg _ h.rdx).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hlast))
    have nS : ((Sym.reg .rsi).eval E).toNat = 40 * (W.V.exts.length - i) := hE ▸ (congrArg _ h.rsi).trans ((BitVec.toNat_ofNat _ _).trans (by omega))
    have vO : offT.eval E = WitLayer.offOf W.V.exts[i] (roundOf x W t) (x.M.r0 t / 2 + g) := by
      have f1 : (Sym.load 1 24 8).eval E = BitVec.ofNat 64 W.V.exts[i].first := BitVec.eq_of_toNat_eq (by rw [nF, BitVec.toNat_ofNat]; omega)
      have f2 : (Sym.load 1 32 8).eval E = BitVec.ofNat 64 W.V.exts[i].count := BitVec.eq_of_toNat_eq (by rw [nC, BitVec.toNat_ofNat]; omega)
      have f3 : (Sym.reg .rcx).eval E = BitVec.ofNat 64 (roundOf x W t) := hE ▸ h.rcx
      have f4 : (Sym.reg .rdx).eval E = BitVec.ofNat 64 (x.M.r0 t / 2 + g) := hE ▸ h.rdx
      unfold offT WitLayer.offOf
      have b3 : ∀ (o : BinOp) (p q : Sym), (Sym.bin o .W64 p q).eval E = BinOp.apply o .W64 (p.eval E) (q.eval E) := fun _ _ _ ↦ rfl
      rw [b3, b3, b3, b3, f1, f2, f3, f4]
      simp only [BinOp.apply, low_W64, ext_W64]
      refine congrArg (· * _) ?_
      generalize BitVec.ofNat 64 W.V.exts[i].count * BitVec.ofNat 64 (roundOf x W t) = y
      generalize BitVec.ofNat 64 (x.M.r0 t / 2 + g) = y1
      generalize BitVec.ofNat 64 W.V.exts[i].first = y2
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
      ac_rfl
    have keep : ∀ {S : SState} {s : MachineState}, Match E S s.data → writesWithin S [] = true → bodyOk S (.rbx :: .r14 :: []) = true → InBlk x T a v t g s.data :=
      fun h1 h2 h3 ↦ (h.toInBlk.still hx ht hg W1.wf (hE ▸ h1) h2 h3).1
    refine W1.walk hx.toOk.lift hp w140 (ret := 0) hpc (hE ▸ hm) (by ats) ?_
    rw [hE]
    have found : x.M.r0 t / 2 + g < W.V.exts[i].first + W.V.exts[i].count → i = j := fun hlt ↦ by
      by_contra hne
      exact h2 i (by omega) hlt
    refine ⟨fun s ⟨k1, c1, k3⟩ ↦ ?_, fun s ⟨k1, c1, k3⟩ ↦ ?_, fun s ⟨k1, c1, k3⟩ ↦ ?_, fun s ⟨k1, c1, k3⟩ ↦ ?_, fun s ⟨k1, c1, k3⟩ ↦ ?_, trivial⟩
    · ev [nS] at c1
      omega
    · ev [nS, nF, nC, nD] at c1
      have hne : i ≠ j := by rintro rfl; omega
      obtain ⟨I, st1⟩ := h.toInBlk.still hx ht hg W1.wf (hE ▸ k1) (L := [.rcx, .rdx]) (by decide +kernel) (by decide +kernel)
      refine .done _ (.inl ⟨by omega, k3, ⟨⟨I, (st1 _ (by simp)).trans h.rcx, (st1 _ (by simp)).trans h.rdx⟩, ?_, ?_⟩⟩)
      · refine (k1.regs .rax (.bin .add .W64 (.lit 40) (.reg .rax)) (by decide +kernel)).trans ?_
        have f : (Sym.reg .rax).eval E = W.V.extsPtr + BitVec.ofNat 64 (40 * i) + BitVec.ofInt 64 (-40) := hE ▸ h.rax
        rw [ProverAsm.Bus.X64.Sort.ev_add, RowsSums.nv_lit, f, show 40 * (i + 1) = 40 * i + 40 by omega, BitVec.ofNat_add]
        generalize BitVec.ofNat 64 (40 * i) = y
        bv_omega
      · refine (k1.regs .rsi (.bin .add .W64 (.lit 18446744073709551576) (.reg .rsi)) (by decide +kernel)).trans (BitVec.eq_of_toNat_eq ?_)
        rw [tn_add, nS, tn_lit, BitVec.toNat_ofNat]
        omega
    all_goals
      have hlt : x.M.r0 t / 2 + g < W.V.exts[i].first + W.V.exts[i].count := by
        have c2 := c1
        simp only [CondsOk, AllOf] at c2
        have c3 : (SBool.not (.cmp .ult .W64 (.reg .rdx) (.bin .add .W64 (.load 1 32 8) (.load 1 24 8)))).eval E = false := by tauto
        rw [cv_not, cv_ult, tn_add, nD, nC, nF] at c3
        simp only [Bool.not_eq_false', decide_eq_true_eq] at c3
        omega
      obtain rfl := found hlt
      obtain ⟨p1, p2⟩ := bounds_pass (E := E) (off := offT) nL (congrArg _ vO) ho
    · exact absurd (p1.symm.trans c1.1) (by decide)
    · exact absurd (p2.symm.trans c1.1) (by decide)
    · have I := keep k1 (by decide +kernel) (by decide +kernel)
      obtain ⟨b1, b2⟩ := hx.blockAt (List.mem_append_left _ (List.getElem_mem hil)) ho I.body.mem
      have e13 : reg s.data .r13 = W.V.exts[i].ptr + WitLayer.offOf W.V.exts[i] (roundOf x W t) (x.M.r0 t / 2 + g) <<< 3 := by
        rw [← vO]
        refine (k1.regs .r13 (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 offT (.lit 3))) (by decide +kernel)).trans ?_
        have f : (Sym.load 1 8 8).eval E = W.V.exts[i].ptr := hE ▸ ldW rfl w1
        rw [← f]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rfl
      exact .done _ (.inr ⟨k3, I, fun w hw ↦ by rw [e13, hv]; exact b1 w hw, e13 ▸ b2⟩)
  intro n
  induction n with
  | zero => intro i hi st hpc h; exact (step i (by omega) hpc h).monoR fun s hs ↦ hs.resolve_left fun h ↦ by omega
  | succ n ih => intro i hi st hpc h; exact (step i (by omega) hpc h).bindR fun s hs ↦ hs.elim (fun h ↦ ih (i + 1) (by omega) h.2.1 h.2.2) fun h ↦ .done _ h

/-- **The padding's block.** -/
theorem pad_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) (hg : 2 * g < x.M.n t) {e : WitLayer.Ext}
    (he : W.V.pad = some e) (ho : (WitLayer.padOff e (roundOf x W t)).toNat + 12800 ≤ e.len)
    (hv : ∀ w, WitLayer.blocksOf W.V (roundOf x W t) (x.M.r0 t / 2 + g) w = e.dat ((WitLayer.padOff e (roundOf x W t)).toNat + w)) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 164)) (h : LayerSt x W T a v t g st.data) (hdi : reg st.data .rdi = T.wit) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 177) ∧ SrcSt x W T a v t g s.data) st := by
  have hin : e ∈ W.V.exts ++ W.V.pad.toList := by rw [he]; simp
  obtain ⟨c, hc, RE, eE⟩ : ∃ c : BitVec 64, c ≠ WitLayer.noneCap ∧ Rg x (some a) (.fix, T.wit, 88) ∧ ∀ l d, Mem x (some a) l d → AllOf (fun w ↦ WordAt d (T.wit + BitVec.ofNat 64 w.1) 8 w.2)
      [(24, c.toNat), (32, e.ptr.toNat), (40, e.len), (48, e.first), (56, e.count)] := by
    obtain ⟨c, h1, h2⟩ := hx.padR he
    exact ⟨c, h1, h2 (some a)⟩
  obtain ⟨w1, w2, w3, w4, w5, -⟩ := eE _ _ h.body.mem
  have ok1 := (hx.extOk hin).1
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F), (T.wit, 88)] [1] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, T.wit, 88)]) ⟨hx.toOk.locR, RE, trivial⟩ rfl
  have hm : Match (wenv st.data [(x.B, x.F), (T.wit, 88)] [1] 0) s164 st.data :=
    match_ofMachine_ro ⟨hx.hF.symm, rfl, trivial⟩ ⟨h.rsp, hdi.trans (ptr0 _).symm, trivial⟩ trivial trivial trivial
  generalize hE : wenv st.data [(x.B, x.F), (T.wit, 88)] [1] 0 = E at hm
  have nL : ((Sym.load 1 40 8).eval E).toNat = e.len := hE ▸ loadN rfl w3
  have nK : ((Sym.load 1 24 8).eval E).toNat = c.toNat := hE ▸ loadN rfl w1
  have vO : padT.eval E = WitLayer.padOff e (roundOf x W t) := by
    have f2 : (Sym.load 1 56 8).eval E = BitVec.ofNat 64 e.count := hE ▸ ld (b := T.wit) rfl w5
    have f3 : (Sym.reg .rcx).eval E = BitVec.ofNat 64 (roundOf x W t) := hE ▸ h.rcx
    unfold padT WitLayer.padOff
    have b3 : ∀ (o : BinOp) (p q : Sym), (Sym.bin o .W64 p q).eval E = BinOp.apply o .W64 (p.eval E) (q.eval E) := fun _ _ _ ↦ rfl
    rw [b3, b3, f2, f3]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  obtain ⟨p1, p2⟩ := bounds_pass (E := E) (off := padT) nL (congrArg _ vO) ho
  refine W1.walk hx.toOk.lift hp w164 (ret := 0) hpc (hE ▸ hm) (by ats) ?_
  rw [hE]
  refine ⟨fun s ⟨k1, c1, k3⟩ ↦ ?_, fun s ⟨k1, c1, k3⟩ ↦ ?_, fun s ⟨k1, c1, k3⟩ ↦ ?_, fun s ⟨k1, c1, k3⟩ ↦ ?_, trivial⟩
  · ev [nK] at c1
    exact absurd (BitVec.eq_of_toNat_eq c1) hc
  · exact absurd (p1.symm.trans c1.1) (by decide)
  · exact absurd (p2.symm.trans c1.1) (by decide)
  · have I : InBlk x T a v t g s.data := (h.toInBlk.still hx ht hg W1.wf (hE ▸ k1) (by decide +kernel) (L := []) (by decide +kernel)).1
    obtain ⟨b1, b2⟩ := hx.blockAt hin ho I.body.mem
    have e13 : reg s.data .r13 = e.ptr + WitLayer.padOff e (roundOf x W t) <<< 3 := by
      rw [← vO]
      refine (k1.regs .r13 (.bin .add .W64 (.load 1 32 8) (.bin .shl .W64 padT (.lit 3))) (by decide +kernel)).trans ?_
      have f : (Sym.load 1 32 8).eval E = e.ptr := hE ▸ ldW rfl w2
      rw [← f]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    exact .done _ ⟨k3, I, fun w hw ↦ by rw [e13, hv]; exact b1 w hw, e13 ▸ b2⟩

/-- **A block's address**, from the loop's head. -/
theorem src_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) (hg : 2 * g < x.M.n t) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 123)) (h : BlkSt x T a v t g st.data) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 177) ∧ SrcSt x W T a v t g s.data) st := by
  obtain ⟨n1, -, -, -, hr0, hseg, hblk⟩ := hx.task ht
  have hsg : x.M.seg t < 2 ^ 64 := by
    have := hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold NoWrap at this
    omega
  obtain ⟨RL, eL⟩ := hx.layerR (some a)
  obtain ⟨RW, eW⟩ := hx.witR (some a)
  obtain ⟨RR, eR⟩ := hx.roundR hseg (some a)
  obtain ⟨l8, l16, l24, -⟩ := eL _ _ h.body.mem
  obtain ⟨t8, t16, t80, -⟩ := eW _ _ h.body.mem
  obtain ⟨r0, -⟩ := eR _ _ h.body.mem
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F), (T.layer, 32), (T.rounds + BitVec.ofNat 64 (8 * x.M.seg t), 8), (T.wit, 88)] [1, 2, 3] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, T.layer, 32), (.fix, T.rounds + BitVec.ofNat 64 (8 * x.M.seg t), 8), (.fix, T.wit, 88)])
      ⟨hx.toOk.locR, RL, RR, RW, trivial⟩ rfl
  have n64 := h.body.mem.loadN (o := 64) (n := x.M.r0 t / 2) (by simp [lBlk]) (by omega) (rs := [(T.layer, 32), (T.rounds + BitVec.ofNat 64 (8 * x.M.seg t), 8), (T.wit, 88)])
    (ro := [1, 2, 3]) (ret := 0)
  have hm : Match (wenv st.data [(x.B, x.F), (T.layer, 32), (T.rounds + BitVec.ofNat 64 (8 * x.M.seg t), 8), (T.wit, 88)] [1, 2, 3] 0) s123 st.data := by
    refine match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, rfl, trivial⟩ ⟨h.rsp, h.rcx.trans (ptr0 _).symm, trivial⟩ trivial trivial ⟨?_, (ldW (b := T.layer) rfl l24).trans (ptr0 _).symm, trivial⟩
    refine (congrArg₂ (· + ·) (ldW (b := T.layer) rfl l8) (congrArg (· * BitVec.ofNat 64 8) h.r15)).trans ?_
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
    exact (ptr0 _).symm
  generalize hE : wenv st.data [(x.B, x.F), (T.layer, 32), (T.rounds + BitVec.ofNat 64 (8 * x.M.seg t), 8), (T.wit, 88)] [1, 2, 3] 0 = E at hm n64
  have nS : ((Sym.reg .r15).eval E).toNat = x.M.seg t := hE ▸ (congrArg _ h.r15).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hsg))
  have nG : ((Sym.reg .r14).eval E).toNat = g := hE ▸ (congrArg _ h.r14).trans ((BitVec.toNat_ofNat _ _).trans (by omega))
  have nR : ((Sym.load 1 16 8).eval E).toNat = W.rounds.length := hE ▸ loadN rfl l16
  have nW : ((Sym.load 3 80 8).eval E).toNat = W.V.written := hE ▸ loadN rfl t80
  obtain ⟨e, off, h1, h2⟩ := hblk g hg
  have core : ∀ {S : SState} {s : MachineState}, Match E S s.data → writesWithin S [] = true → bodyOk S (.rbx :: .r14 :: []) = true → S.reg .rcx = some (.load 2 0 8) →
      S.reg .rdx = some (.bin .add .W64 (.reg .r14) (.load 0 64 8)) → LayerSt x W T a v t g s.data := fun h1 h2 h3 h4 h5 ↦
    ⟨(h.toInBlk.still hx ht hg W1.wf (hE ▸ h1) h2 h3).1, (h1.regs _ _ h4).trans (hE ▸ ld rfl r0), (h1.regs _ _ h5).trans (BitVec.eq_of_toNat_eq (by
      rw [tn_add, nG, n64, BitVec.toNat_ofNat, Nat.add_comm]))⟩
  refine W1.walk hx.toOk.lift hp w123 (ret := 0) hpc (hE ▸ hm) (by ats) ?_
  rw [hE]
  refine ⟨fun s ⟨k1, c1, k3⟩ ↦ ?_, fun s ⟨k1, c1, k3⟩ ↦ ?_, fun s ⟨k1, c1, k3⟩ ↦ ?_, trivial⟩
  · ev [nS, nR] at c1
    omega
  · ev [nS, nR, nG, n64, nW] at c1
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨h1, rfl⟩ := h1
    refine pad_go hx hb hp ht hg h1 h2 (fun w ↦ ?_) k3 (core k1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      ((k1.regs .rdi (.load 1 24 8) (by decide +kernel)).trans (hE ▸ ldW (b := T.layer) rfl l24))
    unfold WitLayer.blocksOf
    rw [ite_eq_right (by omega), h1]
  · ev [nS, nR, nG, n64, nW] at c1
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨h1, rfl⟩ := h1
    have h1' := h1
    unfold WitLayer.WitV.extOf at h1
    rw [List.find?_eq_some_iff_getElem] at h1
    obtain ⟨q1, j, hj, rfl, q2⟩ := h1
    refine srch_go hx hb hp ht hg hj (by simpa using q1) (fun i hi ↦ by simpa using q2 i hi) h2 (fun w ↦ ?_) j 0 (by omega) k3
      ⟨core k1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), ?_, ?_⟩
    · unfold WitLayer.blocksOf
      rw [ite_eq_left (by omega), h1']
    · refine (k1.regs .rax (.bin .add .W64 (.lit 18446744073709551576) (.load 3 8 8)) (by decide +kernel)).trans ?_
      have f : (Sym.load 3 8 8).eval E = W.V.extsPtr := hE ▸ ldW (b := T.wit) rfl t8
      show BitVec.ofNat 64 18446744073709551576 + (Sym.load 3 8 8).eval E = _
      rw [f]
      generalize W.V.extsPtr = y
      bv_omega
    · have f : (Sym.load 3 16 8).eval E = BitVec.ofNat 64 W.V.exts.length := hE ▸ ld (b := T.wit) rfl t16
      have f1 := RowsSums.nv_shl f (n := 3) (by decide)
      refine (k1.regs .rsi (.bin .add .W64 (.bin .shl .W64 (.load 3 16 8) (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 (.load 3 16 8) (.lit 3)) (.lit 4))) (by decide +kernel)).trans
        ((RowsSums.nv_add f1 (RowsSums.nv_mul f1 4)).trans (congrArg _ (by omega)))

end

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass
