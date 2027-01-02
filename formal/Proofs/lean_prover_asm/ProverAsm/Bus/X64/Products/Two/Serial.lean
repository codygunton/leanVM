module

public import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Heavy

/-!
# A turn of the loop over the first messages, and its serial vertical path

`AtTree`: what a turn reads. `head_tree`: from 3207 to the scalar path (3271), the serial vertical path (3300) or the parallel one (3235). `small_tree`: the serial vertical path, which has one task at most, to 3192 with the
message gathered.
-/

namespace ProverAsm.Bus.X64.Products.Two

open ProverAsm.Statement.TranscriptTier (VecHdr)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Model.Gkr (SplitEq Msg add4)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **What a turn of the loop reads**: the weights in the buffers `W`, and the tree `t`'s state `s` in `b`, which stands for the table `u` of `2 ^ i` rows and has no groups. -/
structure AtTree (m0 : MachineData) (W : EqBufs) (eq : SplitEq) (t : Nat) (b : TreeBufs) (s : Layer) (u : Array E) (i : Nat) (m : MachineData) : Prop where
  first : FirstEq m0 W eq m
  state : TreeStateAt m.dmem (gf m0 (1808 + 104 * t)) b s u i
  groups : s.groups = #[]
  small : i ≤ 56

/-- The closure's environment words at `o`. -/
def envW (m0 : MachineData) (b : TreeBufs) (s : Layer) : List (BitVec 64) := [gf m0 1680, gf m0 1216, b.op, BitVec.ofNat 64 s.ones.length, b.vp, BitVec.ofNat 64 s.values.size]

end

public section

theorem wr_eq : clear LoopW.wr 1216 80 = true ∧ ∀ t < 3, clear LoopW.wr (1808 + 104 * t) 104 = true := by decide

section
variable {m0 m m' : MachineData} {W : EqBufs} {eq : SplitEq} {t : Nat} {b : TreeBufs} {s : Layer} {u : Array E} {i : Nat} {hold : List (BitVec 64 × Nat)}

/-- **The turn's objects across a stretch of the loop.** -/
theorem AtTree.keep (h : AtTree m0 W eq t b s u i m) (ht : t < 3) (hf : FrSame m0 LoopW.wr m.dmem m'.dmem) (ho : OwnSame hold m.dmem m'.dmem) (hW : ∀ x ∈ W.blocks, x ∈ hold) (hb : ∀ x ∈ b.blocks, x ∈ hold) : AtTree m0 W eq t b s u i m' := by
  have w : ∀ {o v : Nat}, clear LoopW.wr o 8 = true → o + 8 ≤ 3072 → FW m0 m o v → FW m0 m' o v := fun h1 h2 h3 ↦ hf.word h1 h2 h3
  have hs : ∀ t : Fin 3, clear LoopW.wr (1344 + 8 * t.val) 8 = true := by decide
  exact ⟨⟨h.first.weights.keep (hf.ag wr_eq.1 (by decide)) ho hW, ⟨w rfl (by decide) h.first.lo.1, w rfl (by decide) h.first.lo.2⟩, ⟨w rfl (by decide) h.first.hi.1, w rfl (by decide) h.first.hi.2⟩,
    ⟨w rfl (by decide) h.first.bits.1, h.first.bits.2⟩, w rfl (by decide) h.first.mask, fun t ↦ w (hs t) (by omega) (h.first.states t)⟩, h.state.keep (hf.ag (wr_eq.2 t ht) (by omega)) ho hb, h.groups, h.small⟩

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {W : EqBufs} {eq : SplitEq} {t : Nat} {b : TreeBufs} {s : Layer} {u : Array E} {i : Nat}

local notation "Path'" => Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

set_option maxHeartbeats 1000000 in
/-- **The head of a turn**: the scalar path up to 1023 rows, the serial vertical path up to 2048 scalars, else the parallel one. -/
theorem head_tree (H : Home') (hp : Placed productsCode k) (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (ht : t < 3) (A : AtTree m0 W eq t b s u i st.data) (hpc : st.pc = Host.addrOf (k + 3207))
    (hcx : reg st.data .rcx = gf m0 (1344 + 8 * t)) (hdx : reg st.data .rdx = BitVec.ofNat 64 t) (h14 : reg st.data .r14 = BitVec.ofNat 64 eq.loBits) (hW : ∀ x ∈ W.blocks, x ∈ hold) (hb : ∀ x ∈ b.blocks, x ∈ hold) (hs : Reaches s0 st)
    (scalar : ∀ st', s.logicalRows ≤ 1023 → st'.pc = Host.addrOf (k + 3271) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → AtTree m0 W eq t b s u i st'.data →
      FW m0 st'.data 368 t → FW m0 st'.data 416 (gf m0 (1344 + 8 * t)).toNat → reg st'.data .rcx = gf m0 (1808 + 104 * t) → reg st'.data .r14 = BitVec.ofNat 64 eq.loBits → Reaches s0 st' → Eventually (step1 Host.exe) Q st')
    (vertical : ∀ st', 1023 < s.logicalRows → (s.values.size ≤ 2048 ∧ st'.pc = Host.addrOf (k + 3300) ∨ 2048 < s.values.size ∧ st'.pc = Host.addrOf (k + 3235)) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data →
      AtTree m0 W eq t b s u i st'.data → FW m0 st'.data 368 t → FW m0 st'.data 416 (gf m0 (1344 + 8 * t)).toNat → (∀ j < 6, FW m0 st'.data (1728 + 8 * j) ((envW m0 b s).getD j 0).toNat) → FW m0 st'.data 1680 ((s.values.size + 63) / 64) →
      reg st'.data .r12 = BitVec.ofNat 64 (((s.values.size + 63) / 64 + 31) / 32) → reg st'.data .r14 = BitVec.ofNat 64 eq.loBits → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have St := stored_of A.state A.small A.groups
  have hrows : s.logicalRows < 2 ^ 64 := by rw [A.state.ok.rows]; exact Nat.pow_lt_pow_right (by decide) (by have := A.small; omega)
  have hsz := St.wrap
  have w : ∀ {o v : Nat}, UsizeAt st.data.dmem (off (gf m0 (1808 + 104 * t)) o) v → FW m0 st.data (1808 + 104 * t + o) v := fun h ↦ by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
    rwa [off, ← gf_add] at this
  obtain ⟨⟨⟨c, -, hvp, hvn, -⟩, -⟩, -, -, ⟨q, ⟨c', -, hop, hon, -⟩, -⟩, hr⟩ := A.state.layer
  obtain ⟨-, -, -, -, -, -, hbo⟩ := A.state.bufs
  rw [Array.length_toList] at hvn
  have hon' := w (o := 88) (v := s.ones.length) (by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at hon; exact hon)
  have honl : s.ones.length < 2 ^ 64 := hon'.2 ▸ wordOf_lt_pow _ _ 8
  let vs : List (BitVec 64) := [0, 0, 0, BitVec.ofNat 64 s.logicalRows, b.vp, BitVec.ofNat 64 s.values.size, b.op, BitVec.ofNat 64 s.ones.length]
  have hrs : (LoopW.head t).regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  have nat : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have keep : ∀ {st1 : MachineState} {L1 : List (Nat × Nat)}, Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st1.data → FrSame m0 L1 st.data.dmem st1.data.dmem →
      (∀ q, ¬ scratchRet m0 S q → (([] : List (Nat × Nat × Nat)) ≠ [] → ¬ InRange (0 : BitVec 64) 0 q) → st1.data.dmem.get? q = st.data.dmem.get? q) → (L1.all fun r ↦ Nat.ble r.2 r.1 || LoopW.wr.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true →
      AtTree m0 W eq t b s u i st1.data := fun P1 f1 q1 hl ↦
    A.keep ht (f1.mono hl) (fun x hx q hq ↦ q1 q (P.kept.own_stk H (P.mem hx) hq) fun h ↦ (h rfl).elim) hW hb
  have words : ∀ {m : MachineData}, AllOf (fun x : Nat × Sym ↦ WordAt m.dmem (gf m0 x.1) 8 (x.2.eval ((LoopW.head t).envAt k (ghosts m0 vs) st.data)).toNat) [(1728, .ptr 0 ((1680 + 8 : Nat) : Int)), (1736, .ptr 0 ((1216 + 8 : Nat) : Int)), (1744, .var 24),
      (1752, .var 25), (1760, .var 22), (1768, .var 23)] → ∀ j < 6, FW m0 m (1728 + 8 * j) ((envW m0 b s).getD j 0).toNat := fun h j hj ↦ by
    obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := h
    match j, hj with
    | 0, _ => rw [← show _ = (envW m0 b s).getD 0 0 from frame_ptr (k := k) (st := st) H hrs 1680]; exact h0
    | 1, _ => rw [← show _ = (envW m0 b s).getD 1 0 from frame_ptr (k := k) (st := st) H hrs 1216]; exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4
    | 5, _ => exact h5
  have lt : ∀ {m : MachineData}, WordAt m.dmem (gf m0 368) 8 (BitVec.ofNat 64 t).toNat → FW m0 m 368 t := fun h ↦ by rw [nat (by omega)] at h; exact h
  have grp : ∀ {m : MachineData}, WordAt m.dmem (gf m0 1680) 8 (LoopW.groupsS.eval ((LoopW.head t).envAt k (ghosts m0 vs) st.data)).toNat → FW m0 m 1680 ((s.values.size + 63) / 64) := fun h ↦ by
    rw [groupsS_eval rfl (by omega), nat (by omega)] at h
    exact h
  refine P.walk H (psIn g m0) hp (LoopW.head_ok t ht) (bs := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil hpc ⟨hcx.trans (frame_ptr H hrs _).symm, hdx, trivial⟩
    (fs := [(1344 + 8 * t, .ptr 0 ((1808 + 104 * t + 8 : Nat) : Int)), (1808 + 104 * t + 96, .var 21), (1808 + 104 * t + 8, .var 22), (1808 + 104 * t + 16, .var 23), (1808 + 104 * t + 80, .var 24), (1808 + 104 * t + 88, .var 25)]) (ms := [])
    ⟨by show FW m0 _ _ ((Sym.ptr 0 ((1808 + 104 * t + 8 : Nat) : Int)).eval _).toNat; rw [frame_ptr H hrs]; exact A.first.states ⟨t, ht⟩, by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat hrows]; exact w hr, w hvp, by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat (by omega)]; exact w hvn, w hbo,
      by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat honl]; exact hon', trivial⟩ trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) hs ⟨fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · simp only [LoopW.wHead, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> cases hp'
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
    have c1 := leC_eval (env := (LoopW.head t).envAt k (ghosts m0 vs) st.data) (a := .var 21) rfl hrows (by decide) G.conds.1
    exact scalar st1 (of_decide_eq_true c1.symm) (G.stop _ rfl) P1 (keep P1 f1 q1 rfl) (lt w1.1) (by rw [← frame_ptr (k := k) (st := st) H hrs]; exact w1.2.1) (r1.1.trans (frame_ptr H hrs _)) (r1.2.2.2.1.trans h14) hs1
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
    have c1 := leC_eval (env := (LoopW.head t).envAt k (ghosts m0 vs) st.data) (a := .var 23) rfl (by omega) (by decide) G.conds.1
    have c2 := leC_eval (env := (LoopW.head t).envAt k (ghosts m0 vs) st.data) (a := .var 21) rfl hrows (by decide) G.conds.2.1
    exact vertical st1 (Nat.lt_of_not_le (of_decide_eq_false c2.symm)) (.inl ⟨of_decide_eq_true c1.symm, G.stop _ rfl⟩) P1 (keep P1 f1 q1 rfl) (lt w1.1) (by rw [← frame_ptr (k := k) (st := st) H hrs]; exact w1.2.1) (words w1.2.2.2) (grp w1.2.2.1)
      (r1.1.trans (tasksS_eval rfl (by omega))) (r1.2.2.2.1.trans h14) hs1
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
    have c1 := leC_eval (env := (LoopW.head t).envAt k (ghosts m0 vs) st.data) (a := .var 23) rfl (by omega) (by decide) G.conds.1
    have c2 := leC_eval (env := (LoopW.head t).envAt k (ghosts m0 vs) st.data) (a := .var 21) rfl hrows (by decide) G.conds.2.1
    exact vertical st1 (Nat.lt_of_not_le (of_decide_eq_false c2.symm)) (.inr ⟨Nat.lt_of_not_le (of_decide_eq_false c1.symm), G.stop _ rfl⟩) P1 (keep P1 f1 q1 rfl) (lt w1.1) (by rw [← frame_ptr (k := k) (st := st) H hrs]; exact w1.2.1) (words w1.2.2.2) (grp w1.2.2.1)
      (r1.1.trans (tasksS_eval rfl (by omega))) (r1.2.2.2.1.trans h14) hs1

set_option maxHeartbeats 1000000 in
/-- **The serial vertical path**: at most 2048 scalars, so at most one task. -/
theorem small_tree (H : Home') (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata)
    (hsp : VMessageSpec rt Sr) (hSr : Sr + 3184 ≤ S) (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (ht : t < 3) (A : AtTree m0 W eq t b s u i st.data) (hpc : st.pc = Host.addrOf (k + 3300))
    (hn : s.values.size ≤ 2048) (hfit : EqFits eq ((s.values.size + 63) / 64) ∧ LoFits eq ((s.values.size + 63) / 64)) (henv : ∀ j < 6, FW m0 st.data (1728 + 8 * j) ((envW m0 b s).getD j 0).toNat) (hg : FW m0 st.data 1680 ((s.values.size + 63) / 64))
    (h12 : reg st.data .r12 = BitVec.ofNat 64 (((s.values.size + 63) / 64 + 31) / 32)) (hW : ∀ x ∈ W.blocks, x ∈ hold) (hb : ∀ x ∈ b.blocks, x ∈ hold) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 3192) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → AtTree m0 W eq t b s u i st'.data → (∀ o, o = 368 ∨ o = 416 → ∀ v, FW m0 st.data o v → FW m0 st'.data o v) →
      reg st'.data .r14 = reg st.data .r14 → Gathered m0 st'.data (ProverAsm.Model.Gkr.Vertical.message s.values s.ones eq) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have St := stored_of A.state A.small A.groups
  let N := ((s.values.size + 63) / 64 + 31) / 32
  have hN : N ≤ 1 := by omega
  let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 N] ++ envW m0 b s
  have hrs : LoopW.small.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  refine P.walk H (psIn g m0) hp LoopW.small_ok (bs := [(1088, 32), (1120, 32), (1152, 32)]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs (fun _ h ↦ by cases h) .nil hpc ⟨h12, trivial⟩
    (fs := [(1728, .var 21), (1736, .var 22), (1744, .var 23), (1752, .var 24), (1760, .var 25), (1768, .var 26)]) (ms := [])
    ⟨henv 0 (by decide), henv 1 (by decide), henv 2 (by decide), henv 3 (by decide), henv 4 (by decide), henv 5 (by decide), trivial⟩ trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) hs
    ⟨fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · simp only [LoopW.wSmall, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hp'
  · -- No task.
    obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
    have c1 := zeroS_eval (env := LoopW.small.envAt k (ghosts m0 vs) st.data) (a := .var 20) (x := N) rfl (by omega) G.conds.1
    have hm : ProverAsm.Model.Gkr.Vertical.message s.values s.ones eq = 0 := by
      show ProverAsm.Model.Gkr.sumTasks N _ = 0
      rw [of_decide_eq_true c1.symm]
      rfl
    refine cont st1 (G.stop _ rfl) P1 (A.keep ht (f1.mono (by decide)) (fun x hx q hq ↦ q1 q (P.kept.own_stk H (P.mem hx) hq) fun h ↦ (h rfl).elim) hW hb) (fun o ho v h ↦ ?_) r1.2.2.1 (fun j hj ↦ ?_) hs1
    · rcases ho with rfl | rfl <;> exact f1.word rfl (by decide) h
    · rw [hm, msgW_zero]
      have := mem_of_allOf w1 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      exact this
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
    have c1 := zeroS_eval (env := LoopW.small.envAt k (ghosts m0 vs) st.data) (a := .var 20) (x := N) rfl (by omega) G.conds.1
    have hN1 : N = 1 := by have := of_decide_eq_false c1.symm; omega
    have hpos : 0 < (s.values.size + 63) / 64 := by omega
    obtain ⟨g1, g2⟩ := G.stop _ rfl
    have A1 := A.keep (m' := st1.data) ht (f1.mono (by decide)) (fun x hx q hq ↦ q1 q (P.kept.own_stk H (P.mem hx) hq) fun h ↦ (h rfl).elim) hW hb
    have e1 : ∀ j < 6, FW m0 st1.data (2336 + 8 * j) ((envW m0 b s).getD j 0).toNat := fun j hj ↦ by
      have h := mem_of_allOf w1 (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact h
    have nat : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    have St1 := stored_of A1.state A1.small A1.groups
    have hol : s.ones.length < 2 ^ 64 := by
      obtain ⟨-, -, -, ⟨q, ⟨c', -, -, hon, -⟩, -⟩, -⟩ := A.state.layer
      have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hon
      exact this.2 ▸ wordOf_lt_pow _ _ 8
    have e3 : FW m0 st1.data (2336 + 24) (BitVec.ofNat 64 s.ones.length).toNat := e1 3 (by decide)
    have e5 : FW m0 st1.data (2336 + 40) (BitVec.ofNat 64 s.values.size).toNat := e1 5 (by decide)
    rw [nat hol] at e3
    rw [nat (by omega)] at e5
    have env := v_env H (o := 2336) (by decide) A1.first.weights St1 hW hb (e1 0 (by decide)) (e1 1 (by decide)) (e1 2 (by decide)) e3 (e1 4 (by decide)) e5 (f1.word rfl (by decide) hg)
    refine vmsg_call H hop Rt hT P1 hsp hSr g1 (r1.1.trans (frame_ptr H hrs 1472)) (.inr rfl) (r1.2.1.trans (frame_ptr H hrs 2336)) (task := 0) (by rw [r1.2.2.1]; rfl) env (by rw [Nat.zero_mul]; exact hpos) St1.wrap hfit.1 hfit.2
      A.state.ok.sorted (by decide) hs1 fun st2 hpc2 P2 f2 r2 o2 M hs2 ↦ ?_
    -- The task's message.
    have A2 := A1.keep (m' := st2.data) ht (f2.mono (by decide)) (fun x hx ↦ o2 x (P.mem hx)) hW hb
    let f := ProverAsm.Model.Gkr.Vertical.messageTask s.values s.ones eq 0
    let vs2 : List (BitVec 64) := [0, 0] ++ (List.range 12).map (msgW f)
    have gh : ∀ j < 12, ghosts m0 vs2 (20 + j) = msgW f j := fun j hj ↦ by
      rw [ghosts, ite_eq_right (by omega), show 20 + j - 18 = j + 2 by omega, List.getD_eq_getElem?_getD]
      simp only [vs2, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_map]
      rw [List.getElem?_range hj]
      rfl
    have hrs2 : LoopW.smallRet.regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
    refine P2.walk H (psIn g m0) hp LoopW.smallRet_ok (bs := [(1088, 32), (1120, 32), (1152, 32), (1472, 32)]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs2 (fun _ h ↦ by cases h) .nil (hpc2.trans g2)
      ⟨(r2 .rbx rfl).trans r1.2.2.2.1, (r2 .r12 rfl).trans (r1.2.2.2.2.1.trans (congrArg (BitVec.ofNat 64) hN1)), trivial⟩
      (fs := ((List.range 12).map fun j ↦ (1472 + 8 * j, Sym.var (20 + j))) ++ (List.range 12).map fun j ↦ (LoopW.accOff.getD j 0, Sym.lit 0)) (ms := []) (allOf_intro fun x hx ↦ ?_) trivial trivial trivial (c := (0, 0)) (.inl rfl)
      (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs2 ⟨fun st3 G3 hs3 hlv3 ↦ ?_, trivial⟩
    · rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx <;> have hj := List.mem_range.mp hj
      · show FW m0 st2.data _ (ghosts m0 vs2 (20 + j)).toNat
        rw [gh j hj]
        exact msg_words M hj
      · have h := mem_of_allOf w1 (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
        exact f2.word ((by decide : ∀ j < 12, clear [(1472, 1568)] (LoopW.accOff.getD j 0) 8 = true) j hj) ((by decide : ∀ j < 12, LoopW.accOff.getD j 0 + 8 ≤ 3072) j hj) h
    obtain ⟨P3, q3⟩ := hlv3 rfl
    obtain ⟨-, f3, -, r3, w3, -⟩ := G3.live rfl
    have hm : ProverAsm.Model.Gkr.Vertical.message s.values s.ones eq = add4 0 f := by
      show ProverAsm.Model.Gkr.sumTasks N _ = _
      rw [hN1]
      rfl
    refine cont st3 (G3.stop _ rfl) P3 (A2.keep ht (f3.mono (by decide)) (fun x hx q hq ↦ q3 q (P2.kept.own_stk H (P.mem hx) hq) fun h ↦ (h rfl).elim) hW hb) (fun o ho v h ↦ ?_)
      (r3.2.2.1.trans ((r2 .r14 rfl).trans r1.2.2.2.2.2.2.2.1)) (fun j hj ↦ ?_) hs3
    · rcases ho with rfl | rfl <;> exact f3.word rfl (by decide) (f2.word rfl (by decide) (f1.word rfl (by decide) h))
    · rw [hm, msgW_add, msgW_zero]
      have h := mem_of_allOf w3 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      have e : (Sym.bin .xor .W64 (.lit 0) (.var (20 + j))).eval (LoopW.smallRet.envAt k (ghosts m0 vs2) st2.data) = 0 ^^^ msgW f j := by
        show BinOp.apply .xor .W64 (BitVec.ofNat 64 0) (ghosts m0 vs2 (20 + j)) = _
        rw [gh j hj, Lin.xor_apply]
        rfl
      rw [← e]
      exact h

set_option maxHeartbeats 1000000 in
/-- **The end of a turn**: the gathered message goes to its place, and the next turn begins, or the loop ends. -/
theorem store_tree (H : Home') (hp : Placed productsCode k) (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (ht : t < 3) (hpc : st.pc = Host.addrOf (k + 3192)) {f : Msg} (G : Gathered m0 st.data f) (w1 : FW m0 st.data 368 t)
    (w2 : FW m0 st.data 416 (gf m0 (1344 + 8 * t)).toNat) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + if t = 2 then 5067 else 3207) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [(672 + 96 * t, 672 + 96 * t + 96)] st.data.dmem st'.data.dmem →
      OwnSame hold st.data.dmem st'.data.dmem → reg st'.data .rcx = gf m0 (1344 + 8 * (t + 1)) → reg st'.data .rdx = BitVec.ofNat 64 (t + 1) → reg st'.data .r14 = reg st.data .r14 → MsgAt st'.data.dmem (gf m0 (672 + 96 * t)) f → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  let vs : List (BitVec 64) := [0, 0] ++ (List.range 12).map (msgW f)
  have gh : ∀ j < 12, ghosts m0 vs (20 + j) = msgW f j := fun j hj ↦ by
    rw [ghosts, ite_eq_right (by omega), show 20 + j - 18 = j + 2 by omega, List.getD_eq_getElem?_getD]
    simp only [vs, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_map]
    rw [List.getElem?_range hj]
    rfl
  have hrs : (LoopW.store t).regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  refine P.walk H (psIn g m0) hp (LoopW.store_ok t ht) (bs := [(1088, 32), (1120, 32), (1152, 32)]) (xs := []) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs (fun _ h ↦ by cases h) .nil hpc trivial
    (fs := (368, .lit t) :: (416, .ptr 0 ((1344 + 8 * t + 8 : Nat) : Int)) :: (List.range 12).map fun j ↦ (LoopW.accOff.getD j 0, Sym.var (20 + j))) (ms := []) ⟨?_, ?_, allOf_intro fun x hx ↦ ?_⟩ trivial trivial trivial (c := (0, 0)) (.inl rfl)
    (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs ⟨fun st1 G1 hs1 hlv ↦ ?_, trivial⟩
  · show FW m0 st.data 368 (BitVec.ofNat 64 t).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact w1
  · show FW m0 st.data 416 ((Sym.ptr 0 ((1344 + 8 * t + 8 : Nat) : Int)).eval _).toNat
    rw [frame_ptr H hrs]
    exact w2
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hj := List.mem_range.mp hj
    show FW m0 st.data _ (ghosts m0 vs (20 + j)).toNat
    rw [gh j hj]
    exact G j hj
  obtain ⟨P1, q1⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, w1, -⟩ := G1.live rfl
  refine cont st1 (G1.stop _ rfl) P1 f1 (fun x hx q hq ↦ q1 q (P.kept.own_stk H (P.mem hx) hq) fun h ↦ (h rfl).elim) (r1.1.trans (frame_ptr H hrs _)) r1.2.1 r1.2.2.2.2.1 (msg_at H (by omega) fun j hj ↦ ?_) hs1
  have h := mem_of_allOf w1 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have h' : FW m0 st1.data (672 + 96 * t + 8 * j) (ghosts m0 vs (20 + j)).toNat := h
  rwa [gh j hj] at h'

end

end

#guard_axioms store_tree
#guard_axioms head_tree
#guard_axioms small_tree

end ProverAsm.Bus.X64.Products.Two
