module

public import ProverAsm.Bus.X64.Balance.Steps.Filled
public import ProverAsm.Bus.X64.Balance.Forms.Step

/-!
# `prove_balance`'s groups: `group[0]`'s terms cloned

With terms (`n > 0`), `filled`'s clone of `group[0]` copies their `48 n` bytes (directives 1923 to 1936):
`__rust_alloc(48 n, 8)` (1923), a null result a stop (1924), `memcpy(new, terms, 48 n)` (1930, `copyCall`), the
clone's fields to the registers and ghosts that 1936 reads (1931). The copy holds `group[0]`'s terms (`TermsCopy`),
from `memcpy`'s bytes (`moved_of_bytes`) and the terms' layout (`termbuf_move`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Leaves (LeafBlock)

@[expose] public section

/-! ## Facts -/

/-- The ghosts `CloneG` reads. -/
def cloneG : List Nat := [1002, 1008, 1009, 1010, 1011, 1034, 1035, 1036]

/-- The clone's fields where the ghosts holding them are as they were. -/
theorem CloneG.keep {g g' : Nat → BitVec 64} {b : LeafBlock} (h : CloneG g b) (hg : ∀ j ∈ cloneG, g' j = g j) :
    CloneG g' b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have e : ∀ j ∈ cloneG, g' j = g j := hg
  exact ⟨(e 1002 (by decide)).trans h1, (e 1008 (by decide)).trans h2, (e 1009 (by decide)).trans h3,
    (e 1010 (by decide)).trans h4, (e 1011 (by decide)).trans h5, (e 1034 (by decide)).trans h6,
    (e 1035 (by decide)).trans h7, (e 1036 (by decide)).trans h8⟩

/-- **`memcpy`'s bytes**: `bytesOf d s n` at `t` in `d'`, the source data memory, are the `n` bytes from `s` moved. -/
theorem moved_of_bytes {d d' : DataMem} {s t : BitVec 64} {n : Nat}
    (h : BytesAt d' t (NativeRustcX64.bytesOf d s n)) (hm : Mapped d s n) : Moved d s d' t n := fun o ho => by
  have hl : (NativeRustcX64.bytesOf d s n).length = n := by simp [NativeRustcX64.bytesOf]
  rw [h o (by rw [hl]; exact ho)]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm o ho)
  have e : (NativeRustcX64.bytesOf d s n)[o] = (d.get? (s + BitVec.ofNat 64 o)).getD 0 := by
    simp [NativeRustcX64.bytesOf]
  rw [e, hy]
  rfl

/-- `memcpy(new, terms, 48 n)` at 1930, back at 1931: `n` to R13 (ghost 31), the copy to R14 (32). -/
def copyCall : CallB :=
  { B := c1931, p := 7, res := [], σ := some [(31, .var 34), (32, .var 35)], ws := some [⟨0, 0, 8, .retAddr⟩],
    args := [(.rdi, .var 33), (.rsi, .var 32), (.rdx, .var 31)] }

/-! ## Steps -/

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **The terms' copy's `__rust_alloc(48 n, 8)`** (1923 to 1924). -/
theorem e1923_1924 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hral : RustAllocSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1923 (BaseB rt S σ0 m0 a c1923 Q1923) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1923 (.callTo
      { B := c1924, p := 7, res := [(.rax, 31)], σ := some [(32, .var 33), (33, .var 34), (34, .var 35)],
        ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 32), (.rsi, .var 31)] }) lf = true)
    {st1 : MachineState} (hl : lf.Holds (c1923.envAt k g st.data) k st1)
    (hstop : lf.stop = .call rustAllocLabel 1924) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1924
      (BaseB rt S σ0 m0 a c1924 Q1924) g' st2 (rtRel σ0.own)) st1 := by
  have hS : fsz ≤ S := by omega
  have hσ := leafOk_call_sigma rfl hok
  have hws := leafOk_call_ws rfl hok
  obtain ⟨-, -, -, -, -, -, w, i, Ln, ns, p, ks, cap, xs, bs, tq, L1, -, hG, -, -, hn0, h31, h32, -⟩ := hA.p
  have htw := (GS.first hG.1).2.2.2
  unfold NoWrap at htw
  have hrdi : (reg st1.data .rdi).toNat = (g 32).toNat := by
    rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ (leafOk_call_arg hok (r := .rdi) (v := .var 32) (by simp))]
    rfl
  have hrsi : (reg st1.data .rsi).toNat = 8 := by
    rw [show reg st1.data .rsi = _ from hl.1.regs .rsi _ (leafOk_call_arg hok (r := .rsi) (v := .var 31) (by simp))]
    show (g 31).toNat = _
    rw [h31]
    rfl
  have hpos : 0 < (g 32).toNat := by rw [h32, toNat_ofNat_lt (by omega)]; omega
  have hrs : c1924.rs = rsF ++ [] := (List.append_nil _).symm
  have hpsB : c1924.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1924.rs.length - 7)).all c1924.born.contains = true := by decide
  have hbd : c1924.bounds = alignF ++ [] := (List.append_nil _).symm
  refine (alloc_stepB h hSr hA (List.append_nil _).symm rfl hok hl hstop rfl rfl hrs hpsB hborn hbd
    (Pc := fun σ m => RtPre rt Sr σ m ∧ 0 < (reg m .rdi).toNat ∧ PowTwo (reg m .rsi).toNat ∧ ProverAsm.Runtime.CallRule m)
    (Qc := fun σ m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (fun p ↦ p.toNat % (reg m .rsi).toNat = 0) Host.refuses) ∧ m'.df = false)
    (fun σ => hral σ) (fun _ h1 h2 => ⟨h1, by rw [hrdi]; exact hpos, ⟨3, by rw [hrsi]⟩, h2⟩) (n := (g 32).toNat) hpos
    (al := fun p ↦ p.toNat % 8 = 0)
    (fun _ _ hq => by rw [hrdi, hrsi] at hq; exact hq) ?_).mono fun _ h => ⟨_, h⟩
  intro st2 σ σ1 L hs1 hreg hq hs2 hkeep hal
  have hk0 := blk_kept h hS hA hreg hs1.2.2.1 hl.1 (leafOk_call_within hok) (limOk_of (leafOk_call_low hok).1)
    (by unfold limOf; rw [hws]; rfl)
  have hσ' : sigmaOf c1923 c1924 lf.S (exOf [(.rax, 31)] []) = [(32, .var 33), (33, .var 34), (34, .var 35)] := hσ
  set g' := gC (sigmaOf c1923 c1924 lf.S (exOf [(.rax, 31)] [])) [(.rax, 31)] [] (c1923.envAt k g st.data)
    st2.data with hg'
  have hg : ∀ j, j ≠ 31 → g' j = (sv [(32, .var 33), (33, .var 34), (34, .var 35)] j).eval (c1923.envAt k g st.data) :=
    fun j hj => by
      rw [hg', hσ', gC_sv]
      simp only [List.find?]
      split <;> simp_all
  have hkp : ∀ j, 35 < j → g' j = g j := fun j hj => (hg j (by omega)).trans (sv_eval_of (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> dsimp only <;> omega) _)
  have g31 : g' 31 = reg st2.data .rax := gC_rax _ 31 _ _
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, L1, hL, hG, h8, h100, hn0, -, h32, h33, h34, h35, hcg⟩ := hq
  have htw := (GS.first hG.1).2.2.2
  unfold NoWrap at htw
  have e32 : (g 32).toNat = 48 * (bs.getD 0 default).terms.size := by rw [h32, toNat_ofNat_lt (by omega)]
  have hup : ∀ q, InBlk L1 q → InBlk L q := fun q hq => by rw [hL]; exact InBlk.cons hq _
  have hLe : got (reg st2.data .rax) (g 32).toNat ++ L =
      got (g' 31) (48 * (bs.getD 0 default).terms.size) ++ (g' 112, 88) :: L1 := by
    rw [g31, hkp 112 (by decide), ← hL, e32]
  have a112 : (g' 112).toNat % 8 = 0 := by rw [hkp 112 (by decide)]; exact h8
  have a31 : (g' 31).toNat % 8 = 0 := by
    rw [g31]
    by_cases h0 : reg st2.data .rax = 0
    · rw [h0]; rfl
    · exact hal h0
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, xs, bs, tq, L1, hLe,
    hG.keep (fun j hj => hkp j (by simp [gsG, gsG', gctxG] at hj; omega))
      (fun q hq => (hkeep q (hup q hq)).trans (hk0 q (hup q hq))),
    a112, (hkp 100 (by decide)).trans h100, hn0, a31, (hg 32 (by decide)).trans h33,
    (hg 33 (by decide)).trans h34, (hg 34 (by decide)).trans h35,
    hcg.keep fun j hj => hkp j (by simp [cloneG] at hj; omega)⟩

/-- **The copy's buffer nonnull** (1924 to 1930): `memcpy`'s arguments. -/
theorem e1924_1930 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1924 (BaseB rt S σ0 m0 a c1924 Q1924) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1924 (.edge c1930 7 (some [(31, .var 33), (33, .var 31), (35, .var 31)]) (some []))
      lf = true)
    {st' : MachineState} (hl : lf.Holds (c1924.envAt k g st.data) k st') (hnz : g 31 ≠ 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1930 (BaseB rt S σ0 m0 a c1930 Q1930)
      (gOf (sigmaOf c1924 c1930 lf.S) (c1924.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1930.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1930.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1930.rs.length - 7)).all c1930.born.contains = true := by decide
  have hbd : c1930.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, L1, hL, hG, h8, h100, hn0, h31, h32, h33, h34, hcg⟩ := hq
  have hgot : got (g 31) (48 * (bs.getD 0 default).terms.size) = [(g 31, 48 * (bs.getD 0 default).terms.size)] := by
    unfold got; split <;> simp_all
  rw [hgot, List.singleton_append] at hL
  set g' := gOf (sigmaOf c1924 c1930 lf.S) (c1924.envAt k g st.data) with hg'
  have hkp : ∀ j, 35 < j → g' j = g j := fun j hj => by
    rw [hg', gOf_sv hσ]
    exact sv_eval_of (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> dsimp only <;> omega) _
  have g31 : g' 31 = g 33 := by rw [hg', hσ]; rfl
  have g32 : g' 32 = g 32 := by rw [hg', hσ]; rfl
  have g33 : g' 33 = g 31 := by rw [hg', hσ]; rfl
  have g34 : g' 34 = g 34 := by rw [hg', hσ]; rfl
  have g35 : g' 35 = g 31 := by rw [hg', hσ]; rfl
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, xs, bs, tq, L1,
    by rw [g33, hkp 112 (by decide)]; exact hL,
    hG.keep (fun j hj => hkp j (by simp [gsG, gsG', gctxG] at hj; omega))
      (fun q hq => hk q (by rw [hL]; exact InBlk.cons (InBlk.cons hq _) _)),
    by rw [hkp 112 (by decide)]; exact h8, (hkp 100 (by decide)).trans h100, hn0, by rw [g33]; exact hnz,
    by rw [g33]; exact h31, g35.trans g33.symm, g32.trans h32, g31.trans h33, g34.trans h34,
    hcg.keep fun j hj => hkp j (by simp [cloneG] at hj; omega)⟩

/-- **`memcpy(dst, src, n)`** into the newest block (from a cut `A` with the frame's regions, to `c.B` likewise): the
destination (ghost `jd`) the head of the blocks `(dst, n) :: L'`, the source (`js`) `n` bytes in a block of `L'`, `n`
in ghost `jn`. After it the `n` bytes at the destination those at the source, `L'`'s bytes kept, at `c.B` with
`BaseB c.B Q'` given `Q'` there, or at a stop. -/
theorem e_copy (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hcpy : MemcpySpec rt Sr)
    {A : Cut2} {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hrsA : A.rs = rsF ++ []) (hlabA : A.labels = labsF) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A Q) g st (rtRel σ0.own))
    {c : CallB} (hp7 : c.p = 7) (hcp : c.cp = []) (hcl : c.clim = []) (hws : c.ws = some [⟨0, 0, 8, .retAddr⟩])
    (hrs : c.B.rs = rsF ++ [])
    (hbd : c.B.bounds = alignF ++ []) (hal : c.B.aliases = [])
    {lf : Leaf} (hok : leafOk A (.callTo c) lf = true) {st1 : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st1) (hstop : lf.stop = .call "memcpy" c.B.i) {jd js jn : Nat}
    (hd : (.rdi, .var jd) ∈ c.args) (hs : (.rsi, .var js) ∈ c.args) (hn : (.rdx, .var jn) ∈ c.args)
    (hQ : ∀ σ L, Q σ L g st.data → ∃ L', L = (g jd, (g jn).toNat) :: L' ∧ InL L' (g js) (g jn).toNat ∧
      NoWrap (g js) (g jn).toNat)
    (hB : ∀ (st2 : MachineState) σ σ' L L', Q σ L g st.data → L = (g jd, (g jn).toNat) :: L' →
      StateB rt σ0 m0 a σ' L st2.data → Moved st.data.dmem (g js) st2.data.dmem (g jd) (g jn).toNat →
      (∀ q, InBlk L' q → st2.data.dmem.get? q = st.data.dmem.get? q) →
      Q' σ' L (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c.B
      (BaseB rt S σ0 m0 a c.B Q') (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2 (rtRel σ0.own) ∨ AtStop st2)
        st1 := by
  have hS : fsz ≤ S := by omega
  have hm := hl.1
  have hrdi : reg st1.data .rdi = g jd := hm.regs .rdi _ (leafOk_call_arg hok hd)
  have hrsi : reg st1.data .rsi = g js := hm.regs .rsi _ (leafOk_call_arg hok hs)
  have hrdx : reg st1.data .rdx = g jn := hm.regs .rdx _ (leafOk_call_arg hok hn)
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hrsA, rsF_eq]; rfl
  have hlen7 : A.rs.length = 7 := by rw [hrsA]; rfl
  have hlenB : c.B.rs.length = 7 := by rw [hrs]; rfl
  have hrsp1 := call_rsp hA h0 hm (leafOk_call_low hok).2.2.2
  have hkeep : ∀ σ L, StateB rt σ0 m0 a σ L st1.data → RegOk σ0 S m0 A entryB g L →
      ∀ q, InBlk L q → st1.data.dmem.get? q = st.data.dmem.get? q := fun σ L hs1 hreg =>
    blk_kept h hS hA hreg hs1.2.2.1 hm (leafOk_call_within hok) (limOk_of (leafOk_call_low hok).1)
      (by unfold limOf; rw [leafOk_call_ws hws hok]; rfl)
  -- the destination: the head block
  have hdst : ∀ σ L, StateB rt σ0 m0 a σ L st1.data → Q σ L g st.data →
      (g jd, (g jn).toNat) ∈ L ∧ NoWrap (g jd) (g jn).toNat ∧
        ∀ q, InRange (g jd) (g jn).toNat q → InBlk L q := fun σ L hs1 hq => by
    obtain ⟨L', hL, -, -⟩ := hQ σ L hq
    have hmem : (g jd, (g jn).toNat) ∈ L := by rw [hL]; exact List.mem_cons_self
    have hnw := (hs1.2.2.1.2 _ hmem).2.1.2.1
    refine ⟨hmem, hnw, fun q hq => ?_⟩
    unfold NoWrap at hnw
    rw [inRange_iff (by dsimp only at hnw; omega)] at hq
    exact ⟨_, hmem, hq.1, by dsimp only; omega⟩
  -- a block's byte is not `memcpy`'s scratch
  have hnsc : ∀ σ L, StateB rt σ0 m0 a σ L st1.data → ∀ q, InBlk L q → ¬scratch st1.data Sr q :=
    fun σ L hs1 q hq hc => by
      obtain ⟨-, hs⟩ := scratch_byte h hSr hrsp1 hc
      exact not_src (stack_entry h hs).1 (stack_entry h hs).2 (blk_byte hs1.2.2.1 hq).1
  have hpos : c.B.rs.all (0 < ·.2) = true := by rw [hrs, rsF_eq]; decide
  have hborn : (List.range' 7 (c.B.rs.length - 7)).all c.B.born.contains = true := by rw [hlenB]; rfl
  refine call_stepB h hSr hA hrsA hlabA hok hl hstop hp7 hcp (by rw [hcl]; rfl) hrs hpos hborn hbd
    (Pc := fun _ m => MemcpyPre m ∧ StackOk m Sr ∧ ProverAsm.Runtime.DataRule rt (ProverAsm.Runtime.CopyMem Sr m) m)
    (Qc := fun _ m m' => UpToScratch Sr MemcpyPost m m' ∧ m'.df = false)
    (fun _ m hp => (hcpy m hp).mono fun _ h => .inl h) ?_
    (G := fun _ q => InRange (g jd) (g jn).toNat q) ?_ ?_ ?_
  · -- `memcpy`'s precondition
    intro σ L hs1 hreg hq hpre hdf
    obtain ⟨hmem, hnw, -⟩ := hdst σ L hs1 hq
    obtain ⟨L', hL, hin, htw⟩ := hQ σ L hq
    have hB1 := hs1.2.2.1
    have hup : ∀ q, InBlk L' q → InBlk L q := fun q hq => by rw [hL]; exact InBlk.cons hq _
    have hap : Apart (g jd) (g jn).toNat (g js) (g jn).toNat := by
      have hpr := hB1.1
      rw [hL, List.pairwise_cons] at hpr
      exact apart_inL (y := (g jd, (g jn).toNat)) hpr.1 hin
    have hoff := ((sub_regions h hSr hrsp1 hB1 hpre hmem (b := g jd) (n := (g jn).toNat) (Nat.le_refl _)
      (Nat.le_refl _)).1 _ (List.mem_singleton_self _)).1.2
    have hS1 := hpre.1.1
    dsimp only at hoff
    -- The library's fixed bytes are the runtime's at `σ`: not the destination's, a block's, nor the callee's stack.
    have hrule : ProverAsm.Runtime.DataRule rt (ProverAsm.Runtime.CopyMem Sr st1.data) st1.data :=
      ProverAsm.Runtime.DataRule.of_inv hdf hpre.2.1 fun q hq => hq.elim
        (fun hq => by
          rw [hrdi, hrdx] at hq
          obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
          exact (blk_byte hB1 (InL.byte ⟨_, hmem, Nat.le_refl _, Nat.le_refl _⟩ hnw hj)).2.1)
        (hpre.2.2.2.1 q)
    refine ⟨⟨LibcWitness.stackOk_zero hpre.1, fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_⟩, hpre.1, hrule⟩
    · rw [hrdx] at hj
      rw [hrdi]
      exact (blk_byte hB1 (InL.byte ⟨_, hmem, Nat.le_refl _, Nat.le_refl _⟩ hnw hj)).2.2
    · rw [hrdx] at hj
      rw [hrsi]
      exact (blk_byte hB1 (hup _ (InL.byte hin htw hj))).2.2
    · show (reg st1.data .rdi).toNat + (reg st1.data .rdx).toNat ≤ 2 ^ 64
      rw [hrdi, hrdx]
      exact hnw
    · show (reg st1.data .rsi).toNat + (reg st1.data .rdx).toNat ≤ 2 ^ 64
      rw [hrsi, hrdx]
      exact htw
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hrdi, hrsi, hrdx]
      exact hap
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hrdi, hrdx]
      unfold Apart at hoff ⊢
      rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS1] at hoff
      omega
  · -- its return: memory changed only in the destination and the scratch stack
    rintro σ L d2 hs1 hreg hq ⟨⟨⟨dm, ⟨-, -, hso, hsv⟩, hsc⟩, hk⟩, hdf2⟩
    obtain ⟨-, -, hin⟩ := hdst σ L hs1 hq
    have hpre := callee_rtPre h.toBalanceEntry hSr hrsp1 hs1.2.1 hs1.1
    have hfr : SameOutside st1.data.dmem d2.dmem (fun q => InRange (g jd) (g jn).toNat q ∨ scratch st1.data Sr q) :=
      fun q hq => (hsc q fun h => hq (.inr h)).trans (hso q fun h => hq (.inl (by rwa [hrdi, hrdx] at h)))
    have hnown : ∀ q, InRange (g jd) (g jn).toNat q ∨ scratch st1.data Sr q → ¬σ.own q := fun q hq => by
      rcases hq with hq | hq
      · exact (blk_byte hs1.2.2.1 (hin q hq)).2.1
      · exact hpre.2.2.2.1 q (LibcWitness.scratch_scratchRet hq)
    refine ⟨σ, LibcWitness.rtPost_frame hpre ⟨hsv.1, hk⟩ hk
        (rt.inv_frame σ _ _ hpre.2.1 fun q hq => hfr q fun hc => hnown q hc hq)
        (fun q hq => hfr q fun hc => hq (hc.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inl h)))
        (fun l hl i hi hq => ?_),
      fun b hb => hb, fun q hq => .inr (hin q hq), fun q hq => (blk_byte hs1.2.2.1 (hin q hq)).2.1, hdf2⟩
    obtain ⟨hw8, -, hno⟩ := (pre_rt h.toBalanceEntry).2.2.2.2.1.1 l hl
    have hm8 : (m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome := by rw [WordAt.get? hw8 hi]; rfl
    exact not_src hm8 (hno i hi) (blk_byte hs1.2.2.1 (hin _ hq)).1
  · -- the destination is none of `A`'s regions
    intro σ r b n hr i hi hG
    exfalso
    obtain ⟨-, -, σa, La, hsa, hrega, hqa⟩ := hA.p
    obtain ⟨-, -, hin⟩ := hdst σa La (StateB.leaf h hS hA hrega hsa hm (leafOk_call_within hok)
      (limOk_of (leafOk_call_low hok).1)) hqa
    rcases Nat.lt_or_ge r 7 with h7 | h7
    · have hold := old_byte h hS hrega (.inl h7) hr i hi
      exact not_src hold.1 hold.2 (blk_byte hsa.2.2.1 (hin _ hG)).1
    · rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get,
        List.getElem?_eq_none (by omega)] at hr
      cases hr
  · -- at `c.B`
    rintro st2 σ σ' L hs1 hreg hq ⟨⟨⟨dm, ⟨-, hby, hso, -⟩, hsc⟩, -⟩, -⟩ hs2
    obtain ⟨hmem, hnw, -⟩ := hdst σ L hs1 hq
    have hk1 := hkeep σ L hs1 hreg
    have hns := hnsc σ L hs1
    obtain ⟨L', hL, hin, htw⟩ := hQ σ L hq
    have hB1 := hs1.2.2.1
    have hup : ∀ q, InBlk L' q → InBlk L q := fun q hq => by rw [hL]; exact InBlk.cons hq _
    have hfr : SameOutside st1.data.dmem st2.data.dmem
        (fun q => InRange (g jd) (g jn).toNat q ∨ scratch st1.data Sr q) :=
      fun q hq => (hsc q fun h => hq (.inr h)).trans (hso q fun h => hq (.inl (by rwa [hrdi, hrdx] at h)))
    have hB1' := hB1
    rw [hL] at hB1'
    have hk2 : ∀ q, InBlk L' q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
      refine (hfr q fun hc => ?_).trans (hk1 q (hup q hq))
      rcases hc with hc | hc
      · unfold NoWrap at hnw
        rw [inRange_iff (by omega)] at hc
        exact not_head hB1' hq ⟨hc.1, by dsimp only; omega⟩
      · exact hns q (hup q hq) hc
    rw [hrdi, hrsi, hrdx] at hby
    have hmov : Moved st.data.dmem (g js) st2.data.dmem (g jd) (g jn).toNat := fun o ho => by
      have hq : InBlk L (g jd + BitVec.ofNat 64 o) := InL.byte ⟨_, hmem, Nat.le_refl _, Nat.le_refl _⟩ hnw ho
      have hsq : InBlk L (g js + BitVec.ofNat 64 o) := hup _ (InL.byte hin htw ho)
      rw [hsc _ (hns _ hq), ← hk1 _ hsq]
      exact moved_of_bytes hby (fun j hj => (blk_byte hB1 (hup _ (InL.byte hin htw hj))).2.2) o ho
    exact ⟨fun r b n h7 hb => (no_new hlenB h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hlenB h7 hb).elim,
      (fun _ hq => by rw [hal] at hq; cases hq), (fun _ hq => by cases hq),
      hB st2 σ σ' L L' hq hL hs2 hmov hk2⟩

/-- **`memcpy(new, terms, 48 n)`** (1930 to 1931): the copy holds `group[0]`'s terms; the other blocks kept. -/
theorem e1930_1931 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hcpy : MemcpySpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1930 (BaseB rt S σ0 m0 a c1930 Q1930) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1930 (.callTo copyCall) lf = true) {st1 : MachineState}
    (hl : lf.Holds (c1930.envAt k g st.data) k st1) (hstop : lf.stop = .call "memcpy" 1931) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1931
      (BaseB rt S σ0 m0 a c1931 Q1931) g' st2 (rtRel σ0.own)) ∨ AtStop st2) st1 := by
  have hσ := leafOk_call_sigma (c := copyCall) rfl hok
  have hd : ((.rdi, .var 33) : Reg64 × Sym) ∈ copyCall.args := List.mem_cons_self
  have hs : ((.rsi, .var 32) : Reg64 × Sym) ∈ copyCall.args := List.mem_cons_of_mem _ List.mem_cons_self
  have hn : ((.rdx, .var 31) : Reg64 × Sym) ∈ copyCall.args :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine (e_copy (A := c1930) (Q' := Q1931) h hSr hcpy (List.append_nil _).symm rfl hA (c := copyCall) rfl rfl rfl rfl
    (List.append_nil _).symm (List.append_nil _).symm rfl hok hl hstop hd hs hn ?_ ?_).mono
    fun _ h => h.imp_left fun h => ⟨_, h⟩
  · rintro σ L ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, L1, hL, hG, -, -, hn0, -, -, -, h32, h31, -, -⟩
    obtain ⟨-, -, hin, htw⟩ := GS.first hG.1
    have hn48 : 48 * (bs.getD 0 default).terms.size < 2 ^ 64 := by have := htw; unfold NoWrap at this; omega
    have e31 : (g 31).toNat = 48 * (bs.getD 0 default).terms.size := by rw [h31, toNat_ofNat_lt hn48]
    refine ⟨(g 112, 88) :: L1, by rw [hL, e31], ?_, by rw [h32, e31]; exact htw⟩
    obtain ⟨x, hx, h1, h2⟩ := hin hn0
    exact ⟨x, List.mem_cons_of_mem _ hx, by rw [h32]; exact h1, by rw [h32, e31]; exact h2⟩
  · rintro st2 σ σ' L L' ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, L1, hL, hG, h8, h100, hn0, hnz, hal, h35, h32, h31,
      h34, hcg⟩ hL' hs2 hmov hk'
    have htw := (GS.first hG.1).2.2.2
    have hn48 : 48 * (bs.getD 0 default).terms.size < 2 ^ 64 := by have := htw; unfold NoWrap at this; omega
    have e31 : (g 31).toNat = 48 * (bs.getD 0 default).terms.size := by rw [h31, toNat_ofNat_lt hn48]
    have hL1 : L' = (g 112, 88) :: L1 := by rw [hL, e31] at hL'; exact (List.cons.inj hL').2.symm
    have hk2 : ∀ q, InBlk L1 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
      hk' q (by rw [hL1]; exact InBlk.cons hq _)
    obtain ⟨hlb, -, -, -⟩ := GS.first hG.1
    rw [h32, e31] at hmov
    have hcopy := termbuf_move hlb.1.2 hmov
    set g' := copyCall.ghosts c1930 lf.S (c1930.envAt k g st.data) st2.data with hg'
    have gv : ∀ j, g' j = (sv [(31, .var 34), (32, .var 35)] j).eval (c1930.envAt k g st.data) := fun j => by
      show gC (sigmaOf c1930 copyCall.B lf.S (exOf copyCall.res copyCall.resM)) copyCall.res copyCall.resM _ _ j = _
      rw [hσ]
      rfl
    have hkp : ∀ j, 32 < j → g' j = g j := fun j hj => (gv j).trans (sv_eval_of (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> dsimp only <;> omega) _)
    have g32 : g' 32 = g 33 := (gv 32).trans h35
    exact ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, L1, by rw [g32, hkp 112 (by decide)]; exact hL,
      hG.keep (fun j hj => hkp j (by simp [gsG, gsG', gctxG] at hj; omega)) hk2,
      by rw [hkp 112 (by decide)]; exact h8, (hkp 100 (by decide)).trans h100, hn0, by rw [g32]; exact hnz,
      by rw [g32]; exact hal, (gv 31).trans h34, by rw [g32]; exact hcopy,
      hcg.keep fun j hj => hkp j (by simp [cloneG] at hj; omega)⟩

/-- **The clone's fields** (1931 to 1936): regions 7 at `group[0]`, 8 at `filled`'s buffer; the copy its terms. -/
theorem e1931_1936 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1931 (BaseB rt S σ0 m0 a c1931 Q1931) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1931 (.edge c1936 7 (some [(31, .var 1002), (32, .var 31), (33, .var 32),
      (60, .var 1008), (61, .var 1009), (62, .var 1010), (63, .var 1011)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1931.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1936 (BaseB rt S σ0 m0 a c1936 Q1936)
      (gOf (sigmaOf c1931 c1936 lf.S) (c1931.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1936.rs = rsF ++ [(100, 88), (112, 88)] := rfl
  have hpos : c1936.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1936.rs.length - 7)).all c1936.born.contains = true := by decide
  have hbd : c1936.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, L1, hL, hG, h8, h100, hn0, hnz, hal, h31, hcp, hcg⟩ := hq
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcg
  set g' := gOf (sigmaOf c1931 c1936 lf.S) (c1931.envAt k g st.data) with hg'
  have hkp : ∀ j, 63 < j → g' j = g j := fun j hj => by
    rw [hg', gOf_sv hσ]
    exact sv_eval_of (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _
  have hup : ∀ q, InBlk L1 q → InBlk L q := fun q hq => by rw [hL]; exact InBlk.cons (InBlk.cons hq _) _
  have g33 : g' 33 = g 32 := by rw [hg', hσ]; rfl
  have g112 : g' 112 = g 112 := hkp 112 (by decide)
  have g100 : g' 100 = g 100 := hkp 100 (by decide)
  obtain ⟨-, hin0, -, -⟩ := GS.first hG.1
  obtain ⟨hblk, hap⟩ := regs78 (g := g') (L1 := L1) (Lt := [(g' 33, 48 * (bs.getD 0 default).terms.size)]) hrs
    (by rw [g112, g33]; exact hL) hs'.2.2.1.1 (by rw [g100, h100]; exact hin0)
  have hmem : (g 32, 48 * (bs.getD 0 default).terms.size) ∈ L := by rw [hL]; exact List.mem_cons_self
  have hnw := (hs'.2.2.1.2 _ hmem).2.1.2.1
  refine ⟨hblk, hap, (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, xs, bs, tq,
    [(g' 33, 48 * (bs.getD 0 default).terms.size)], L1, by rw [g112, g33]; exact hL,
    hG.keep (fun j hj => hkp j (by simp [gsG, gsG', gctxG] at hj; omega)) (fun q hq => hk q (hup q hq)),
    by rw [g112]; exact h8, by rw [g100]; exact h100,
    .inr ⟨hn0, rfl, by rw [g33]; exact hnz, by rw [g33]; exact hal,
      by rw [g33]; exact termbuf_move hcp fun o ho => hk _ (InL.byte ⟨_, hmem, Nat.le_refl _, Nat.le_refl _⟩ hnw ho)⟩,
    by rw [hg', hσ]; exact c1, by rw [hg', hσ]; exact h31, by rw [hg', hσ]; exact c2, by rw [hg', hσ]; exact c3,
    by rw [hg', hσ]; exact c4, by rw [hg', hσ]; exact c5, (hkp 1034 (by decide)).trans c6,
    (hkp 1035 (by decide)).trans c7, (hkp 1036 (by decide)).trans c8⟩

/-! ## The walks -/

/-- **The terms' copy's `__rust_alloc`** (`c1923`). -/
theorem step_c1923 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hral : RustAllocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1923 (BaseB rt S σ0 m0 a c1923 Q1923) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1924 (BaseB rt S σ0 m0 a c1924 Q1924) g st (rtRel σ0.own)) st := by
  have hw := w1923_ok
  rw [w1923] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1923 ⟨rfl, trivial⟩
    ⟨fun st' hl => e1923_1924 h hSr hral hA h1 hl rfl, trivial⟩

/-- **The copy's buffer** (`c1924`): null a stop, else `memcpy`. -/
theorem step_c1924 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1924 (BaseB rt S σ0 m0 a c1924 Q1924) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1930 (BaseB rt S σ0 m0 a c1930 Q1930) g st (rtRel σ0.own)) st := by
  have hw := w1924_ok
  rw [w1924] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  have h1' := h1
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h1'
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1924 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => (stop_leaf hp hA (by rfl) hl.1 h1'.2 (by decide) hl.2.2).mono fun _ h => .inl h,
     fun st' hl => .done _ (.inr ⟨_, e1924_1930 h hS hA h2 hl (c_and_ne (c_eq_f hl.2.1.1))⟩), trivial⟩

/-- **`memcpy`** (`c1930`): after it, at 1931, or a stop. -/
theorem step_c1930 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hcpy : MemcpySpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1930 (BaseB rt S σ0 m0 a c1930 Q1930) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => (∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1931 (BaseB rt S σ0 m0 a c1931 Q1931) g st (rtRel σ0.own)) ∨
      AtStop st) st := by
  have hw := w1930_ok
  rw [w1930] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1930 ⟨rfl, trivial⟩
    ⟨fun st' hl => e1930_1931 h hSr hcpy hA h1 hl rfl, trivial⟩

/-- **The terms copied** (`c1931`): the clone ready. -/
theorem step_c1931 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1931 (BaseB rt S σ0 m0 a c1931 Q1931) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1936 (BaseB rt S σ0 m0 a c1936 Q1936) g st (rtRel σ0.own)) st := by
  have hw := w1931_ok
  rw [w1931] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1931 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1931_1936 h hS hA h1 hl⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
