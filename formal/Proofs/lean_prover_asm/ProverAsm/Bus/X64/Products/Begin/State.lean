module

public import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Walks
public import ProverAsm.Bus.X64.Products.Frame
public import ProverAsm.Bus.X64.Products.Kit.Entry
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.E.Facts
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The state between the copies of the lists of runs

`Inv n ws B`: the first `n` lists are copied, to `B`; the words `ws` of the frame. `Inv.walk`: a walk of the function's start from it. `Inv.copied`: a list's copy, from the call of `malloc`. `Inv.none`: an empty list.
-/

namespace ProverAsm.Bus.X64.Products.Begin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The blocks of the first `n` copies. -/
def runBl (g : ProductsArgs) (n : Nat) (B : Fin 3 → BitVec 64) : List (BitVec 64 × Nat) :=
  (List.finRange 3).flatMap fun t ↦ if t.val < n then (Buf.mk (B t) (g.leaves t).ones.length).block 16 else []

/-- **The first `n` lists of runs are copied**, to the blocks `B`; the frame has the words `ws`; the caller's blocks and the regions that the function writes are as at the entry. -/
structure Inv [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData) (f n : Nat) (ws : List (Nat × Nat))
    (B : Fin 3 → BitVec 64) (σ' : RtState) (m : MachineData) : Prop where
  kept : KeptAt rt S σ T pool wp tb cell sc f (taken g) (g.regions m0) m0 σ' sc.lines (runBl g n B ++ taken g) m
  rbp : reg m .rbp = rspOf m0 - 8#64
  words : ∀ p ∈ ws, FW m0 m p.1 p.2
  same : OwnSame (taken g) m0.dmem m.dmem
  written : ∀ q, InRegions (Kit.written g m0) q → m.dmem.get? q = m0.dmem.get? q
  runs : ∀ t : Fin 3, t.val < n → B t ≠ 0 ∧ (B t).toNat % 8 = 0 ∧ RangesAt m.dmem (B t) (g.leaves t).ones

end

theorem runBl_mem {g : ProductsArgs} {n : Nat} {B : Fin 3 → BitVec 64} {t : Fin 3} (ht : t.val < n) (h0 : (g.leaves t).ones.length ≠ 0) : (B t, 16 * (g.leaves t).ones.length) ∈ runBl g n B :=
  List.mem_flatMap.mpr ⟨t, List.mem_finRange t, by rw [ite_eq_left ht, Buf.block, ite_eq_right h0]; exact List.mem_cons_self⟩

/-- One list more. -/
theorem runBl_succ (g : ProductsArgs) (t : Fin 3) (B : Fin 3 → BitVec 64) (b : BitVec 64) :
    (runBl g (t.val + 1) (Function.update B t b)).Perm ((Buf.mk b (g.leaves t).ones.length).block 16 ++ runBl g t.val B) := by
  have e : List.finRange 3 = [0, 1, 2] := rfl
  unfold runBl
  rw [e, List.perm_iff_count]
  intro a
  match t with
  | 0 => simp [Function.update]
  | 1 => simp [Function.update, Nat.add_comm]
  | 2 => simp [Function.update]; omega

theorem runBl_three (g : ProductsArgs) (B : Bufs) : runBl g 3 B.runs = B.runBlocks g := by
  unfold runBl Bufs.runBlocks
  congr 1
  funext t
  exact ite_eq_left t.isLt

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 m m' : MachineData} {k : Nat} {s0 st st' : MachineState}
  {R : MachineState → Prop} {f f' n : Nat} {ws ws' : List (Nat × Nat)} {B : Fin 3 → BitVec 64} {L : List (Nat × Nat)}

local notation "Inv'" => Inv rt S σ T pool wp tb cell sc g m0
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (written g m0) (g.regions m0) m0

omit [Host] in
theorem ranges_part {d d' : DataMem} {a : BitVec 64} {rs : List (Nat × Nat)} (h : RangesAt d a rs) (hs : ∀ i < 16 * rs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : RangesAt d' a rs :=
  Ag.ranges h hs

/-- **The state goes on** to a state with the same copies. -/
theorem Inv.keep (h : Inv' f n ws B σ' m) (hk : KeptAt rt S σ T pool wp tb cell sc f' (taken g) (g.regions m0) m0 σ'' sc.lines (runBl g n B ++ taken g) m') (hb : reg m' .rbp = reg m .rbp)
    (hf : FrSame m0 L m.dmem m'.dmem) (ho : OwnSame (runBl g n B ++ taken g) m.dmem m'.dmem) (hw : ∀ q, InRegions (Kit.written g m0) q → m'.dmem.get? q = m.dmem.get? q)
    (hs : ∀ p ∈ ws', (p ∈ ws ∧ (clear L p.1 && Nat.ble (p.1 + 8) 3072) = true) ∨ FW m0 m' p.1 p.2) : Inv' f' n ws' B σ'' m' :=
  ⟨hk, hb.trans h.rbp, fun p hp ↦ (hs p hp).elim (fun ⟨h1, h2⟩ ↦ hf.word (Bool.and_eq_true_iff.mp h2).1 (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h2).2) (h.words p h1)) id,
    fun b hb q hq ↦ (ho b (List.mem_append_right _ hb) q hq).trans (h.same b hb q hq), fun q hq ↦ (hw q hq).trans (h.written q hq), fun t ht ↦ by
      obtain ⟨h1, h2, h3⟩ := h.runs t ht
      refine ⟨h1, h2, ranges_part h3 fun i hi ↦ ?_⟩
      exact ho _ (List.mem_append_left _ (runBl_mem ht (by omega))) _ (inRange_lt' hi)⟩

/-- A word of the three `Leaves`. -/
theorem Inv.arg (h : Inv' f n ws B σ' m) {o v : Nat} (ho : o + 8 ≤ 288) (hv : UsizeAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 o) v) : ByteWord m.dmem (reg m0 .rsi + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 v) :=
  ByteWord.ofNat ((ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hv).of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.written _ ⟨(reg m0 .rsi, 3 * leavesBytes), List.mem_append_left _ (.tail _ (.head _)), inRange_lt' (by simp only [leavesBytes]; omega)⟩)

omit [Host] in
theorem malloc_sym : "malloc" ∈ runtimeSyms := by decide +kernel

/-- The regions of this stretch's templates: the three `Leaves`, the GOT slot of `malloc`. -/
abbrev rsB [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) := [(reg m0 .rsi, 288), (gotAddr "malloc", 8)]

theorem rsB_ok (H : Home') (h : Inv' (depth m0) n ws B σ' st.data) : (∀ r ∈ rsB m0, Seen S m0 st.data.dmem r) ∧ (rsB m0).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have hm : (reg m0 .rsi, 288) ∈ Kit.written g m0 := List.mem_append_left _ (.tail _ (.head _))
  refine ⟨fun r hr ↦ ?_, List.pairwise_pair.mpr (Or.symm (got_rw H h.kept malloc_sym hm (Nat.zero_lt_succ _)))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact rw_seen H h.kept hm (Nat.zero_lt_succ _)
  · exact got_seen H h.kept malloc_sym

/-- The ghosts of this stretch's templates. -/
def gB [Kraken.Labels] (m0 : MachineData) (vs : List (BitVec 64)) : Nat → BitVec 64 := ghosts m0 (reg m0 .rsi :: gotAddr "malloc" :: (rspOf m0 - 8#64) :: vs)

/-- **A walk of the start**, from a state with the first `n` lists copied. At each leaf: RSP, RBP, and the ranges of the frame that it writes. -/
theorem Inv.walk (H : Home') (hp : Placed productsCode k) (h : Inv' (depth m0) n ws B σ' st.data) {i ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {vs : List (BitVec 64)} {lv : List Leaf}
    (hw : run code jumpTargets cuts i (tmpl i regs words ret).S = some lv) (hpc : st.pc = Host.addrOf (k + i))
    (hregs : ∀ p ∈ regs, reg st.data p.1 = p.2.eval ((tmpl i regs words ret).envAt k (gB m0 vs) st.data))
    (hwords : ∀ w ∈ words, ByteWord st.data.dmem (((tmpl i regs words ret).envAt k (gB m0 vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval ((tmpl i regs words ret).envAt k (gB m0 vs) st.data)))
    (hret : AllOf (fun lf ↦ lf.stop.RetOk ((tmpl i regs words ret).envAt k (gB m0 vs) st.data) k) lv) (hr : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∃ o lim f', (Has lf.S [(.rsp, .ptr 0 (o : Nat)), (.rbp, .var 20)] && (writesWithin lf.S lim && lim.all fun p ↦ p.1 == 0 && Nat.ble p.2.2 frameSize)) = true ∧ o + f' = depth m0 + 8 ∧
      ∀ st1, lf.Holds ((tmpl i regs words ret).envAt k (gB m0 vs) st.data) k st1 → Reaches s0 st1 →
        (∀ ws' : List (Nat × Nat), (∀ p ∈ ws', (p ∈ ws ∧ (clear (frOf lim) p.1 && Nat.ble (p.1 + 8) 3072) = true) ∨ FW m0 st1.data p.1 p.2) → Inv' f' n ws' B σ' st1.data) → Eventually (step1 Host.exe) R st1) lv) :
    Eventually (step1 Host.exe) R st := by
  have hrs : (tmpl i regs words ret).regions (gB m0 vs) = frameReg m0 :: rsB m0 := rfl
  obtain ⟨sg1, sg2⟩ := rsB_ok H h
  refine tmpl_walk H h.kept hp hw hrs sg1 sg2 hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) hret hr
    (allOf_imp (fun lf hc st1 hl hr1 ↦ ?_) lv cont)
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · exact (h.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact h.rbp
    · exact hregs p hp'
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · rw [base_at (i := 1) hrs rfl, BitVec.add_zero]
      exact got_label h.kept malloc_sym
    · exact hwords w hw'
  · rw [List.mem_singleton.mp hp']
    exact base_at (i := 1) hrs rfl
  · obtain ⟨o, lim, f', hok, hof, hc⟩ := hc
    simp only [Bool.and_eq_true] at hok
    obtain ⟨ok1, ok2, ok3⟩ := hok
    have hlim : ∀ p ∈ lim, p.1 = 0 ∧ p.2.2 ≤ frameSize := fun p hp ↦ by
      have := List.all_eq_true.mp ok3 p hp
      rw [Bool.and_eq_true, beq_iff_eq] at this
      exact ⟨this.1, Nat.le_of_ble_eq_true this.2⟩
    obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H h.kept hrs sg1 sg2 hl (has_reg ok1 (.head _)) hof ok2 (fun p hp ↦ .inl (hlim p hp))
    have hq : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun p hp' hne ↦ absurd (hlim p hp').1 hne
    exact hc st1 hl hr1 fun ws' hs ↦ h.keep hk1 ((tmpl_reg hl (has_reg ok1 (.tail _ (.head _)))).trans h.rbp.symm) hf1 (fun b hb q hq' ↦ hq q (h.kept.own_stk H hb hq'))
      (fun q hq' ↦ hq q fun hx ↦ H.stk_blocks hx (inl_reg hq')) hs

/-- **An empty list**: no block, and a pointer that is no address. -/
theorem Inv.none {t : Fin 3} (h : Inv' f t.val ws B σ' m) (h0 : (g.leaves t).ones.length = 0) : Inv' f (t.val + 1) ws (Function.update B t 8) σ' m := by
  refine ⟨h.kept.perm (List.Perm.append_right _ ((runBl_succ g t B 8).trans (by rw [Buf.block, ite_eq_left h0]; exact .refl _))), h.rbp, h.words, h.same, h.written, fun u hu ↦ ?_⟩
  by_cases e : u = t
  · subst e
    rw [Function.update_self]
    exact ⟨by decide, by decide, by unfold NoWrap; rw [h0]; decide, fun i hi ↦ absurd hi (by omega)⟩
  · rw [Function.update_of_ne e]
    exact h.runs u (by have := Fin.val_ne_of_ne e; omega)

/-- **The list `t` is copied**, from the call of `malloc`. -/
theorem Inv.copied {c : Clone} (K : CloneWalks c) (H : Home') (hp : Placed productsCode k) (hmal : MallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hL : ∀ t : Fin 3, LeavesAt m0.dmem (off (reg m0 .rsi) (leavesBytes * t.val)) (g.bufs t) (g.leaves t))
    {t : Fin 3} (h : Inv' (depth m0 + 8) t.val ws B σ' st.data) (hpc : st.pc = Kraken.label! "malloc") (hret : retOf st.data = Host.addrOf (k + c.ret)) (h0 : (g.leaves t).ones.length ≠ 0)
    (hdi : reg st.data .rdi = BitVec.ofNat 64 (16 * (g.leaves t).ones.length)) (h14 : reg st.data .r14 = (g.bufs t).ones.1) (hlen : reg st.data c.lenR = BitVec.ofNat 64 (g.leaves t).ones.length)
    (hsl : ∀ o ∈ c.slot, o + 8 ≤ 3072) (hi : ∃ i ∈ [48, 125, 203], c.ret = i + 1) (hr : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' buf, st'.pc = Host.addrOf (k + (c.turn + 27)) → reg st'.data .r13 = reg st.data .r13 → reg st'.data c.otherR = reg st.data c.otherR → (c.slot = Option.none → reg st'.data .r9 = buf) →
      (∀ ws' : List (Nat × Nat), (∀ p ∈ ws', (p ∈ ws ∧ (clear (c.slot.map fun o ↦ (o, o + 8)).toList p.1 && Nat.ble (p.1 + 8) 3072) = true) ∨ ∃ o ∈ c.slot, p = (o, buf.toNat)) →
        Inv' (depth m0) (t.val + 1) ws' (Function.update B t buf) σ'' st'.data) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨-, -, -, ⟨cap, v1, v2, v3, v4, v5, v6, v7⟩, v8, v9⟩ := hL t
  have hcap : cap = (g.bufs t).ones.2 := UsizeAt.unique v1 v8
  have hsrc : ((g.bufs t).ones.1, 16 * (g.bufs t).ones.2) ∈ taken g := by
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_filter.mpr ⟨by simp, ?_⟩⟩)
    simp only [decide_eq_true_eq]
    omega
  refine Begin.copied K H hp hmal hSr h.kept hpc hret (src := ((g.bufs t).ones.1, 16 * (g.bufs t).ones.2)) hdi h14 hlen (by omega) (List.mem_append_right _ hsrc) (by simp only; omega) hsl hi hr stop
    fun st1 σ'' buf hpc1 hal M hr1 ↦ ?_
  obtain ⟨g1, g2, g3, g4, g5⟩ := M.regs
  have hlv := own_live M.kept (b := (buf, 16 * (g.leaves t).ones.length)) List.mem_cons_self
  refine cont st1 σ'' buf hpc1 g3 g4 M.addr.1 (fun ws' hs ↦ ⟨M.kept.perm ?_, g1.trans h.rbp, fun p hp' ↦ ?_, fun b hb q hq ↦ (M.other b (List.mem_append_right _ hb) q hq).trans (h.same b hb q hq),
    fun q hq ↦ (M.written q hq).trans (h.written q hq), fun u hu ↦ ?_⟩) hr1
  · refine (List.Perm.append_right _ (runBl_succ g t B buf)).trans ?_
    rw [Buf.block, ite_eq_right h0]
    exact .refl _
  · rcases hs p hp' with ⟨h1, h2⟩ | ⟨o, ho, rfl⟩
    · exact M.frame.word (Bool.and_eq_true_iff.mp h2).1 (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h2).2) (h.words p h1)
    · exact M.addr.2 o ho
  · by_cases e : u = t
    · subst e
      rw [Function.update_self]
      have hal16 : buf.toNat % 8 = 0 := hal 3 (by decide) (by omega)
      have mv : ∀ i < 16 * (g.leaves u).ones.length, st1.data.dmem.get? (buf + BitVec.ofNat 64 i) = m0.dmem.get? ((g.bufs u).ones.1 + BitVec.ofNat 64 i) := fun i hi ↦
        (M.copied i hi).trans (h.same _ hsrc _ (inRange_lt' (by omega)))
      have mu : ∀ {o v : Nat}, o + 8 ≤ 16 * (g.leaves u).ones.length → UsizeAt m0.dmem (off (g.bufs u).ones.1 o) v → UsizeAt st1.data.dmem (off buf o) v := fun {o v} ho hv ↦
        ⟨hv.1, fun i hi ↦ by
          have hi8 : i < 8 := by simpa only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] using hi
          have e1 := mv (o + i) (by omega)
          have e2 := hv.2 i hi
          rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at e2 ⊢
          exact e1.trans e2⟩
      refine ⟨hlv.2.2.1, hal16, hlv.2.1, fun i hi ↦ ⟨mu (by omega) (v9.2 i hi).1, mu (by omega) (v9.2 i hi).2⟩⟩
    · rw [Function.update_of_ne e]
      have hu' : u.val < t.val := by have := Fin.val_ne_of_ne e; omega
      obtain ⟨h1, h2, h3⟩ := h.runs u hu'
      refine ⟨h1, h2, ranges_part h3 fun i hi ↦ ?_⟩
      exact M.other _ (List.mem_append_left _ (runBl_mem hu' (by omega))) _ (inRange_lt' hi)

end

end ProverAsm.Bus.X64.Products.Begin
