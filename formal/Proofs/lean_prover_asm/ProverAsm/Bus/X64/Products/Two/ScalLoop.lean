module

public import ProverAsm.Bus.X64.Products.Two.ScalHead
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Bus.X64.Products.Two.RunsFacts
import ProverAsm.Model.Gkr.Products.Message
import ProverAsm.Heavy

/-!
# The first message of a tree, by rows: the full pairs

`win_loop`: the loop over the windows (3438 to 3455). `scal_tree`: from 3271 to the odd last row (4094), with the sum of the windows gathered and the coarsened runs in a block of their own.
-/

namespace ProverAsm.Bus.X64.Products.Two

open ProverAsm.Statement.TranscriptTier (VecHdr)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Runtime hiding windowRows
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Coarsen (CoarsenAbort)
open ProverAsm.Model.Gkr (SplitEq Msg add4 windowRows coarsen sumTasks)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The message of the full pairs of rows**, by windows, as the model has it. -/
def fullMsg (T : Nat) (s : Layer) (eq : SplitEq) : Msg :=
  let fp := s.values.size / 8
  sumTasks ((fp + windowRows T fp - 1) / windowRows T fp) (rmsWindow (windowRows T fp) fp (coarsen s.ones 1) eq s.values)

/-- **The full pairs are summed** (4094): the gathered message, and what the code for the odd last row reads. -/
structure FullAt (m0 : MachineData) (T : Nat) (eq : SplitEq) (t : Nat) (s : Layer) (c : Buf) (m : MachineData) : Prop where
  runs : c.At m.dmem (gf m0 992) (coarsen s.ones 1).length
  pairs : FW m0 m 1416 (s.values.size / 8)
  state : FW m0 m 96 (gf m0 (1808 + 104 * t)).toNat
  rbx : reg m .rbx = BitVec.ofNat 64 s.values.size
  r14 : reg m .r14 = BitVec.ofNat 64 eq.loBits
  msg : Gathered m0 m (fullMsg T s eq)

end

public section

section
variable [Host] {rt : Runtime} {S Sr Sc : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {W : EqBufs} {t : Nat} {b : TreeBufs} {s : Layer} {u : Array E} {i : Nat} {vars : List E} {c : Buf}

local notation "Path'" => Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

set_option maxHeartbeats 2000000 in
/-- **The loop over the windows**, with `d + 1` of them left. -/
theorem win_loop {eq : SplitEq} (H : Home') (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata)
    (hsp : RmsSpec Sr) (hSr : Sr + 3184 ≤ S) (ht : t < 3) (hW : ∀ x ∈ W.blocks, x ∈ hold) (hb : ∀ x ∈ b.blocks, x ∈ hold) {R fp N : Nat} {id : List (Nat × Nat)} (hR : 0 < R ∧ R ≤ 2 ^ 10) (hN : N = (fp + R - 1) / R) (hfp : fp < 2 ^ 62)
    (hid : ProverAsm.Model.Gkr.Sorted id) (h8 : 8 * fp ≤ s.values.size) (hcov : EqCovers eq fp) (hlo : eq.loBits < 64) (hcb : ∀ x ∈ c.block 16, x ∈ l1 ++ pv.block 1 ++ l2)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 4094) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → AtTree m0 W eq t b s u i st'.data → WinAt m0 t R fp c id st'.data → reg st'.data .rbx = reg st.data .rbx →
      reg st'.data .r14 = reg st.data .r14 → FrSame m0 [(1088, 1184), (1472, 1568)] st.data.dmem st'.data.dmem → Gathered m0 st'.data (sumTasks N (rmsWindow R fp id eq s.values)) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    ∀ (d w : Nat) (st1 : MachineState), w + (d + 1) = N → st1.pc = Host.addrOf (k + 3438) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st1.data → AtTree m0 W eq t b s u i st1.data → WinAt m0 t R fp c id st1.data →
      reg st1.data .r15 = BitVec.ofNat 64 w → reg st1.data .r12 = BitVec.ofNat 64 N → reg st1.data .rbx = reg st.data .rbx → reg st1.data .r14 = reg st.data .r14 → FrSame m0 [(1088, 1184), (1472, 1568)] st.data.dmem st1.data.dmem →
      Gathered m0 st1.data (sumTasks w (rmsWindow R fp id eq s.values)) → Reaches s0 st1 → Eventually (step1 Host.exe) Q st1 := by
  have hN62 : N < 2 ^ 63 := by rw [hN]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  intro d
  induction d with
  | zero | succ d ih =>
    intro w st1 hwd pc1 P1 A1 V1 h15 h12 hbx h14 f01 G1 s1
    have hwN : w < N := by omega
    have hwR : w * R ≤ fp := by
      have h1 : N * R ≤ fp + R - 1 := by rw [hN]; exact Nat.div_mul_le_self _ _
      have h2 : (w + 1) * R ≤ N * R := Nat.mul_le_mul_right R hwN
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
    let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 w]
    have hrs : ScalW.win.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
    refine P1.walk H (psIn g m0) hp ScalW.win_ok (bs := []) (xs := [(.r15, .var 20)]) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil pc1 ⟨h15, trivial⟩ (fs := []) (ms := []) trivial trivial trivial trivial (c := (0, 0)) (.inl rfl)
      (fun w' hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') s1 ⟨fun st2 Gt s2 hlv ↦ ?_, trivial⟩
    obtain ⟨P2, q2⟩ := hlv rfl
    obtain ⟨-, f2, -, r2, -, -⟩ := Gt.live rfl
    obtain ⟨g1, g2⟩ := Gt.stop _ rfl
    have o2 : OwnSame (l1 ++ pv.block 1 ++ l2) st1.data.dmem st2.data.dmem := fun x hx q hq ↦ q2 q (P1.kept.own_stk H hx hq) fun h ↦ (h rfl).elim
    have inh : ∀ x ∈ hold, x ∈ l1 ++ pv.block 1 ++ l2 := fun x hx ↦ P1.mem hx
    have A2 := A1.keep (m' := st2.data) ht (f2.mono (by decide)) (o2.sub inh) hW hb
    have V2 := V1.keep f2 (by decide) o2 hcb
    have St2 := stored_of A2.state A2.small A2.groups
    refine window_call H hop Rt hT P2 hsp hSr ht g1 (r2.1.trans (frame_ptr H hrs 1472)) (r2.2.1.trans (frame_ptr H hrs 2336)) (w := w) (by rw [r2.2.2.1]; show (BitVec.ofNat 64 w).toNat = w; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) A2.first.weights St2 hW hb V2 hcb ?_ hR
      hwR hid hlo h8 hcov (by decide) s2 fun st3 pc3 P3 f3 r3 o3 M s3 ↦ ?_
    · obtain ⟨⟨hv, -⟩, -⟩ := A2.state.layer
      rwa [Array.length_toList] at hv
    have A3 := A2.keep (m' := st3.data) ht (f3.mono (by decide)) (o3.sub inh) hW hb
    have V3 := V2.keep f3 (by decide) o3 hcb
    let fw' := rmsWindow R fp id eq s.values w
    let fs := sumTasks w (rmsWindow R fp id eq s.values)
    have G3 : Gathered m0 st3.data fs := fun j hj ↦ (f2.trans f3).word ((by decide : ∀ j < 12, clear ([] ++ [(1472, 1568)]) (LoopW.accOff.getD j 0) 8 = true) j hj) ((by decide : ∀ j < 12, LoopW.accOff.getD j 0 + 8 ≤ 3072) j hj) (G1 j hj)
    let vs2 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 w, BitVec.ofNat 64 N] ++ (List.range 12).map (msgW fw') ++ (List.range 12).map (msgW fs)
    have gh : ∀ j < 12, ghosts m0 vs2 (22 + j) = msgW fw' j ∧ ghosts m0 vs2 (34 + j) = msgW fs j := fun j hj ↦ by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => exact ⟨rfl, rfl⟩
    have hrs2 : ScalW.winRet.regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
    have hc : ∀ {x : Bool}, (SBool.not (.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 20) (.lit 1)))).eval (ScalW.winRet.envAt k (ghosts m0 vs2) st3.data) = x → x = !decide (N = w + 1) := fun {x} h ↦ by
      have h : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 N) (BinOp.apply .add .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 1))) = x := h
      rw [Lin.add_apply, ← BitVec.ofNat_add, cmp_eq (by omega) (by omega) rfl] at h
      exact h.symm
    refine P3.walk H (psIn g m0) hp ScalW.winRet_ok (bs := [(1088, 32), (1120, 32), (1152, 32), (1472, 32)]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs2 (fun _ h ↦ by cases h) .nil (pc3.trans g2)
      ⟨(r3 .r15 rfl).trans r2.2.2.2.1, (r3 .r12 rfl).trans (r2.2.2.2.2.1.trans h12), trivial⟩
      (fs := ((List.range 12).map fun j ↦ (1472 + 8 * j, Sym.var (22 + j))) ++ (List.range 12).map fun j ↦ (LoopW.accOff.getD j 0, Sym.var (34 + j))) (ms := []) (allOf_intro fun x hx ↦ ?_) trivial trivial trivial (c := (0, 0)) (.inl rfl)
      (fun w' hw p hp' ↦ ?_) s3 ⟨fun st4 G4 s4 hlv4 ↦ ?_, fun st4 G4 s4 hlv4 ↦ ?_, trivial⟩
    · rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx <;> have hj := List.mem_range.mp hj
      · show FW m0 st3.data _ (ghosts m0 vs2 (22 + j)).toNat
        rw [(gh j hj).1]
        exact msg_words M hj
      · show FW m0 st3.data _ (ghosts m0 vs2 (34 + j)).toNat
        rw [(gh j hj).2]
        exact G3 j hj
    · simp only [ScalW.wWinRet, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> cases hp'
    all_goals
      have hc4 := hc G4.conds.1
      obtain ⟨P4, q4⟩ := hlv4 rfl
      obtain ⟨-, f4, -, r4, w4, -⟩ := G4.live rfl
      have o4 : OwnSame (l1 ++ pv.block 1 ++ l2) st3.data.dmem st4.data.dmem := fun x hx q hq ↦ q4 q (P3.kept.own_stk H hx hq) fun h ↦ (h rfl).elim
      have A4 := A3.keep (m' := st4.data) ht (f4.mono (by decide)) (o4.sub inh) hW hb
      have V4 := V3.keep f4 (by decide) o4 hcb
      have f04 := f01.trans (f2.trans (f3.trans f4))
      have Ga : Gathered m0 st4.data (sumTasks (w + 1) (rmsWindow R fp id eq s.values)) := fun j hj ↦ by
        rw [sumTasks_succ, msgW_add]
        have h := mem_of_allOf w4 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
        have e : (Sym.bin .xor .W64 (.var (34 + j)) (.var (22 + j))).eval (ScalW.winRet.envAt k (ghosts m0 vs2) st3.data) = msgW fs j ^^^ msgW fw' j := by
          show BinOp.apply .xor .W64 (ghosts m0 vs2 (34 + j)) (ghosts m0 vs2 (22 + j)) = _
          rw [(gh j hj).1, (gh j hj).2, Lin.xor_apply]
        rw [← e]
        exact h
    · first
      | (exfalso
         have : N = w + 1 := by omega
         rw [decide_eq_true this] at hc4
         cases hc4)
      | refine ih (w + 1) st4 (by omega) (G4.stop _ rfl) P4 A4 V4 (r4.1.trans ?_) r4.2.1 ?_ ?_ (f04.mono (by decide)) Ga s4
        · show BinOp.apply .add .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 1) = _
          rw [Lin.add_apply, ← BitVec.ofNat_add]
        · exact r4.2.2.2.2.2.1.trans ((r3 .rbx rfl).trans (r2.2.2.2.2.2.2.2.2.1.trans hbx))
        · exact r4.2.2.2.2.1.trans ((r3 .r14 rfl).trans (r2.2.2.2.2.2.2.2.1.trans h14))
    · have e : N = w + 1 := by simpa using hc4
      rw [← e] at Ga
      exact cont st4 (G4.stop _ rfl) P4 A4 V4 (r4.2.2.2.1.trans ((r3 .rbx rfl).trans (r2.2.2.2.2.2.2.2.2.1.trans hbx))) (r4.2.2.1.trans ((r3 .r14 rfl).trans (r2.2.2.2.2.2.2.2.1.trans h14))) (f04.mono (by decide)) Ga s4

set_option maxHeartbeats 2000000 in
/-- **The full pairs of rows of a tree of less than 1024 rows.** -/
theorem scal_tree (H : Home') (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata) (hfew : FewThreads T)
    (hsp : RmsSpec Sr) (hSr : Sr + 3184 ≤ S) (hco : CoarsenAbort rt Sc) (hSc : Sc + 3184 ≤ S) (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (ht : t < 3) (A : AtTree m0 W (SplitEq.new vars) t b s u i st.data)
    (hv : vars.length + 1 = i) (hpc : st.pc = Host.addrOf (k + 3271)) (hrows : s.logicalRows ≤ 1023) (hcx : reg st.data .rcx = gf m0 (1808 + 104 * t)) (h14 : reg st.data .r14 = BitVec.ofNat 64 (SplitEq.new vars).loBits)
    (hW : ∀ x ∈ W.blocks, x ∈ hold) (hb : ∀ x ∈ b.blocks, x ∈ hold) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ'' c, st'.pc = Host.addrOf (k + 4094) → Path' LoopW.wr hold h0 lines (depth m0) l1 (c.block 16 ++ l2) σ'' pv sp bytes st'.data → AtTree m0 W (SplitEq.new vars) t b s u i st'.data →
      (∀ o, o = 368 ∨ o = 416 → ∀ v, FW m0 st.data o v → FW m0 st'.data o v) → FullAt m0 T (SplitEq.new vars) t s c st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  let n := s.values.size
  have hr : s.rows = s.values := ProverAsm.Model.Gkr.rows_of_groups s A.groups
  have hsz : n ≤ 4 * s.logicalRows := by have := A.state.ok.rep.2.1; rwa [hr] at this
  have hlen : s.ones.length ≤ 1023 := (runs_few A.state.ok.sorted A.state.ends).trans hrows
  have St := stored_of A.state A.small A.groups
  have w : ∀ {o v : Nat}, UsizeAt st.data.dmem (off (gf m0 (1808 + 104 * t)) o) v → FW m0 st.data (1808 + 104 * t + o) v := fun h ↦ by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
    rwa [off, ← gf_add] at this
  obtain ⟨⟨⟨c0, -, -, hvn, -⟩, -⟩, -, -, ⟨q, ⟨c', -, -, hon, -⟩, -⟩, -⟩ := A.state.layer
  obtain ⟨-, -, -, -, -, -, hbo⟩ := A.state.bufs
  rw [Array.length_toList] at hvn
  have hon' := w (o := 88) (v := s.ones.length) (by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at hon; exact hon)
  let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 n, b.op, BitVec.ofNat 64 s.ones.length]
  have hrs : (ScalW.start t).regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  refine P.walk H (psIn g m0) hp (ScalW.start_ok t ht) (bs := []) (xs := [(.rcx, .ptr 0 ((1808 + 104 * t + 8 : Nat) : Int))]) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil hpc ⟨hcx.trans (frame_ptr H hrs _).symm, trivial⟩
    (fs := [(1808 + 104 * t + 16, .var 20), (1808 + 104 * t + 80, .var 21), (1808 + 104 * t + 88, .var 22)]) (ms := [])
    ⟨by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat64 (by omega)]; exact w hvn, w hbo, by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat64 (by omega)]; exact hon', trivial⟩ trivial trivial trivial (c := (0, 0)) (.inl rfl)
    (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs ⟨fun st1 G s1 hlv ↦ ?_, trivial⟩
  obtain ⟨P1, q1⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
  obtain ⟨g1, g2⟩ := G.stop _ rfl
  obtain ⟨rdi, rsi, rdx, rbx, r15, -, -, r14, -⟩ := r1
  have v8 : (Sym.bin .shr .W64 (.var 20) (.lit 3)).eval ((ScalW.start t).envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (n / 8) := (shr_ofNat (x := n) (by omega) (by decide) : _)
  have o1 : OwnSame hold st.data.dmem st1.data.dmem := fun x hx q hq ↦ q1 q (P.kept.own_stk H (P.mem hx) hq) fun h ↦ (h rfl).elim
  have A1 := A.keep (m' := st1.data) ht (f1.mono rfl) o1 hW hb
  have St1 := stored_of A1.state A1.small A1.groups
  refine P1.coarsen H (psIn g m0) hop hco hSc g1 (o := 992) (ones := s.ones) (rdi.trans (frame_ptr H hrs 992)) (by decide) (by rw [show reg st1.data .rdx = BitVec.ofNat 64 s.ones.length from rdx]; exact nat64 (by omega))
    (by rw [show reg st1.data .rsi = b.op from rsi]; exact St1.ones) (by omega) (fun h0 ↦ ⟨(b.op, 16 * b.ocap), P.mem (hb _ (List.mem_append_right _ ?_)), by rw [show reg st1.data .rsi = b.op from rsi], Nat.mul_le_mul_left _ St.ocap⟩) (by decide) s1 stop
    fun st2 σ2 c pc2 P2 f2 r2 o2 hc2 hr2 s2 ↦ ?_
  · have := St.ocap
    rw [Buf.block, ite_eq_right (by simp only; omega)]
    exact List.mem_singleton_self _
  have inh : ∀ x ∈ hold, x ∈ l1 ++ pv.block 1 ++ l2 := fun x hx ↦ P.mem hx
  have A2 := A1.keep (m' := st2.data) ht (f2.mono (by decide)) (o2.sub inh) hW hb
  have w96 : FW m0 st1.data 96 (gf m0 (1808 + 104 * t)).toNat := (frame_ptr (k := k) (st := st) H hrs (1808 + 104 * t)) ▸ w1.1
  have w2312 : FW m0 st1.data 2312 (gf m0 (1808 + 104 * t)).toNat := (frame_ptr (k := k) (st := st) H hrs (1808 + 104 * t)) ▸ w1.2.1
  have w1416 : FW m0 st1.data 1416 (n / 8) := by
    have h : FW m0 st1.data 1416 ((Sym.bin .shr .W64 (.var 20) (.lit 3)).eval ((ScalW.start t).envAt k (ghosts m0 vs) st.data)).toNat := w1.2.2.1
    rw [v8, nat64 (by omega)] at h
    exact h
  refine scal_count H hp hfew P2 (pc2.trans g2) (n := n) (by omega) ((r2 .rbx rfl).trans rbx) ((r2 .r15 rfl).trans (r15.trans v8)) s2 fun st3 hst3 P3 f3 o3 h143 hb3 w648 he hz s3 ↦ ?_
  have hcb : ∀ x ∈ c.block 16, x ∈ l1 ++ pv.block 1 ++ (c.block 16 ++ l2) := fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)
  have A3 := A2.keep (m' := st3.data) ht (f3.mono (by decide)) (o3.sub fun x hx ↦ P2.mem hx) hW hb
  let fp := n / 8
  let R := windowRows T fp
  have V3 : WinAt m0 t R fp c (coarsen s.ones 1) st3.data := by
    refine ⟨hc2.keep (f3.ag rfl (by decide)), Ag.ranges hr2 fun j hj ↦ ?_, w648, f3.word rfl (by decide) (f2.word rfl (by decide) w1416), f3.word rfl (by decide) (f2.word rfl (by decide) w2312), he⟩
    obtain ⟨x, hx, hq⟩ := buf_in hcb hc2.le (inRange_lt' hj)
    exact o3 x hx _ hq
  have h14' : reg st3.data .r14 = BitVec.ofNat 64 (SplitEq.new vars).loBits := h143.trans ((r2 .r14 rfl).trans (r14.trans h14))
  have fin : ∀ st', st'.pc = Host.addrOf (k + 4094) → Path' LoopW.wr hold h0 lines (depth m0) l1 (c.block 16 ++ l2) σ2 pv sp bytes st'.data → AtTree m0 W (SplitEq.new vars) t b s u i st'.data → WinAt m0 t R fp c (coarsen s.ones 1) st'.data →
      reg st'.data .rbx = reg st3.data .rbx → reg st'.data .r14 = reg st3.data .r14 → FrSame m0 [(1088, 1184), (1472, 1568)] st3.data.dmem st'.data.dmem → Gathered m0 st'.data (fullMsg T s (SplitEq.new vars)) → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st' := fun st' pc' P' A' V' hb' h14x f' G' s' ↦ by
    have f14 := f1.trans (f2.trans (f3.trans f'))
    refine cont st' σ2 c pc' P' A' (fun o ho v h ↦ ?_) ⟨V'.runs, V'.pairs, f'.word rfl (by decide) (f3.word rfl (by decide) (f2.word rfl (by decide) w96)), hb'.trans hb3, h14x.trans h14', G'⟩ s'
    rcases ho with rfl | rfl <;> exact f14.word rfl (by decide) h
  have hG0 : Gathered m0 st3.data 0 := fun j hj ↦ by rw [msgW_zero]; exact hz j hj
  have hR := rows_le T fp
  have hvars : n ≤ 8 * 2 ^ vars.length := by
    have := A.state.ok.rows
    rw [← hv, Nat.pow_succ] at this
    omega
  have hlo := A.first.bits.2
  rcases hst3 with ⟨hpos, pc3, h153, h123⟩ | ⟨h0, pc3⟩
  · have hN : 0 < (fp + R - 1) / R := Nat.div_pos (by have : 0 < fp := hpos; omega) hR.1
    obtain ⟨d, hd⟩ : ∃ d, (fp + R - 1) / R = d + 1 := ⟨(fp + R - 1) / R - 1, by omega⟩
    refine win_loop (st := st3) H hop hp Rt hT hsp hSr ht hW hb hR rfl (by omega) (ProverAsm.Model.Gkr.sorted_coarsen A.state.ok.sorted 1) (by show 8 * (n / 8) ≤ n; omega) (new_covers (by omega)) (by omega) hcb
      (fun st' a1 a2 a3 a4 a5 a6 a7 a8 a9 ↦ fin st' a1 a2 a3 a4 a5 a6 a7 a8 a9) d 0 st3 (by rw [Nat.zero_add]; exact hd.symm) pc3 P3 A3 V3 h153 h123 rfl rfl (fun _ _ _ ↦ rfl) hG0 s3
  · refine fin st3 pc3 P3 A3 V3 rfl rfl (fun _ _ _ ↦ rfl) ?_ s3
    have e : fullMsg T s (SplitEq.new vars) = 0 := by
      unfold fullMsg
      have e0 : s.values.size / 8 = 0 := h0
      have e1 : (0 + windowRows T 0 - 1) / windowRows T 0 = 0 := Nat.div_eq_of_lt (by have := rows_le T 0; omega)
      simp only [e0, e1]
      rfl
    rw [e]
    exact hG0

end

end

#guard_axioms win_loop
#guard_axioms scal_tree

end ProverAsm.Bus.X64.Products.Two
