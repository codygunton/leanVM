module

public import ProverAsm.Bus.X64.Products.Round.Vert.Disp
public import ProverAsm.Bus.X64.Products.Round.Vert.Serial
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Build.Start
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Kit.PathRo
import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Heavy

/-!
# The vertical fold on more threads

`par_run`: from 7685 to 8350, with the end of `serial_run`: the slots, the dispatch, the sum of the slots' messages and the slots' release.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build ProverAsm.Runtime.X64.DispSite
open ProverAsm.Bus.X64.Products.Round.Disp (verticalSite)
open ProverAsm.Bus.X64.Products.Two (allOf_intro)
open ProverAsm.Model.Gkr LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- What the sum over the slots writes of the frame. -/
def wrA : List (Nat × Nat) := (128, 144) :: wrM

/-- What the fold on more threads writes of the frame. -/
def wrQ : List (Nat × Nat) := [(40, 56), (96, 104), (128, 144), (160, 168), (224, 232), (672, 696), (1680, 1696), (2448, 2464)] ++ wrM

end

public section

section
variable [Host] {rt : Runtime} {S Sd Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 m1 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {own hold rest : List (BitVec 64 × Nat)} {d0 : DataMem} {qs : BitVec 64} {L : Fin 3 → TreeBufs} {ls : Fin 3 → Layer} {W : EqBufs} {eq : SplitEq} {c : E} {cs q : Nat → Buf} {p : BitVec 64} {cT : Nat}

local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
local notation "Hold'" => Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0
local notation "it" => tb + addrOf inTaskDtpoffLabel

/-- **`IN_TASK` is cleared** (8130 to 8133). -/
theorem fold_ran (H : Home') (hp : Placed productsCode k) {u : MachineData} (hpc : st.pc = Host.addrOf (k + 8130)) (tw : Twin it st.data u) (h1 : (st.data.dmem.get? it).isSome) (P : Hold' lines (depth m0) own σ' u) (k72 : FW m0 u 72 (it).toNat) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 8133) → Hold' lines (depth m0) own σ' st'.data → FrSame m0 [] u.dmem st'.data.dmem → (∀ x, ¬ scratchRet m0 S x → st'.data.dmem.get? x = u.dmem.get? x) → reg st'.data .r13 = reg st.data .r13 → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hrs : ParW.ran.regions (ghosts m0 [it]) = frameReg m0 :: (it, 1) :: [] := rfl
  have kw : Runtime.WordAt st.data.dmem (gf m0 72) 8 (it).toNat := k72.of_agree fun i hi ↦ (tw.same _ fun e ↦ H.taskOff.1 (e ▸ (by rw [← gf_add]; exact gf_slot H (by omega)))).symm
  refine task_walk H P.kept tw h1 hp ParW.ran_ok.1 ParW.ran_ok.2 (by decide) ⟨rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil hpc (fun x hx ↦ ?_) (fun w hw ↦ ?_) (fun _ h ↦ by cases h) hs ⟨fun st1 p1 _ s1 hlv ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hx]
    exact ((tw.regs _).symm.trans (P.kept.rsp.trans H.gf0.symm)).trans (frame_ptr H hrs 0).symm
  · rw [List.mem_singleton.mp hw]
    exact frame_in H hrs (.of (at_ptr (i := 0) hrs rfl kw) rfl)
  obtain ⟨⟨abp, a13, -⟩, -, i1, z1⟩ := hlv rfl
  have tw1 : Twin it st1.data st1.data := ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, i1⟩
  obtain ⟨k1, f1, q1⟩ := z1 _ tw1
  exact cont st1 (p1 _ rfl) (P.twin H k1 (Eq.trans abp (tw.regs .rbp).symm) f1 (by unfold within; rfl) q1) f1 q1 a13 s1

/-- **The sum over the slots**, since the memory of `m1`, with `w` slots added. -/
structure SumAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 m1 : MachineData) (own hold : List (BitVec 64 × Nat)) (d0 : DataMem) (lines : Nat → BitVec 64 × Nat)
    (qs : BitVec 64) (σ' : RtState) (w : Nat) (m : MachineData) : Prop where
  hold : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0) own σ' m
  rcx : reg m .rcx = BitVec.ofNat 64 (384 * w)
  rax : reg m .rax = BitVec.ofNat 64 (384 * T)
  r13 : reg m .r13 = qs
  words : ∀ i < 36, FW m0 m (msgO i) (xorAll (slotWord (foldView m0 qs T) m1.dmem i) (List.range w)).toNat
  frame : FrSame m0 wrA m1.dmem m.dmem
  same : OwnSame own m1.dmem m.dmem

set_option maxHeartbeats 2000000 in
/-- **One slot.** -/
theorem sum_turn (H : Home') (hp : Placed productsCode k) (hq : (qs, 384 * T) ∈ own) (tags : TagsOk (foldView m0 qs T) m1.dmem) {w : Nat} (hw : w < T) (A : SumAt rt S σ T pool wp tb cell sc g m0 m1 own hold d0 lines qs σ' w st.data)
    (hpc : st.pc = Host.addrOf (k + 8184)) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + if w + 1 = T then 8344 else 8184) → SumAt rt S σ T pool wp tb cell sc g m0 m1 own hold d0 lines qs σ' (w + 1) st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hwq : qs.toNat + 384 * T < 2 ^ 64 := (own_live A.hold.kept hq).2.2.2.2.2
  let a := off qs (384 * w)
  have sa : Seen S m0 st.data.dmem (a, 384) := (own_seen H A.hold.kept hq).part (by simp only; omega) (by decide)
  have vn : ∀ {C : Cut2} {vs : List (BitVec 64)}, ghosts m0 vs 20 = BitVec.ofNat 64 (384 * w) → ParW.nextO.eval (C.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (384 * (w + 1)) := fun {C vs} h ↦ by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 384) (ghosts m0 vs 20) = _
    rw [h, Lin.add_apply, ← BitVec.ofNat_add, Nat.add_comm]
    rfl
  have hal : ∀ {C : Cut2} {vs : List (BitVec 64)}, C.regions (ghosts m0 vs) = frameReg m0 :: [(a, 384)] → ghosts m0 vs 20 = BitVec.ofNat 64 (384 * w) → ghosts m0 vs 22 = qs → (Sym.bin .add .W64 (.var 22) (.var 20)).eval (C.envAt k (ghosts m0 vs) st.data) =
      (C.envAt k (ghosts m0 vs) st.data).base 1 + BitVec.ofInt 64 0 := fun {C vs} hrs h1 h2 ↦ by
    show BinOp.apply .add .W64 (ghosts m0 vs 22) (ghosts m0 vs 20) = _
    rw [base_at (i := 0) (r := (a, 384)) hrs rfl, h1, h2, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, Lin.add_apply]
  have sw : ∀ o, o + 8 ≤ 384 → wordOf st.data.dmem (off a o) 8 = wordOf m1.dmem (off a o) 8 := fun o ho ↦ wordOf_congr fun i hi ↦ A.same _ hq _ (by
    show InRange qs (384 * T) (off (off qs (384 * w)) o + BitVec.ofNat 64 i)
    rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega))
  have mw : ∀ o, o + 8 ≤ 384 → ByteWord st.data.dmem (a + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 (wordOf m1.dmem (off a o) 8)) := fun o ho ↦ .ofNat ⟨fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact sa.map (o + i) (by simp only; omega), sw o ho⟩
  have off0 : off a 0 = a := BitVec.add_zero a
  have slot : ∀ i < 36, slotWord (foldView m0 qs T) m1.dmem i w = if wordOf m1.dmem a 8 % 2 = 1 then BitVec.ofNat 64 (wordOf m1.dmem (off a (8 + 8 * i)) 8) else 0 := fun i hi ↦ accW_vals _ _ _ (show i < 3 * 12 from hi)
  have step : ∀ (i : Nat) (v : BitVec 64), slotWord (foldView m0 qs T) m1.dmem i w = v → xorAll (slotWord (foldView m0 qs T) m1.dmem i) (List.range (w + 1)) = xorAll (slotWord (foldView m0 qs T) m1.dmem i) (List.range w) ^^^ v := fun i v h ↦ by
    rw [List.range_succ, xorAll_append, xorAll_cons, h]
    congr 1
    exact BitVec.xor_zero
  -- The end of a walk over the slot.
  have leaf : ∀ {C : Cut2} {vs : List (BitVec 64)} {w0 : Want} {b : Bool} {j : Nat} (st1 : MachineState), ghosts m0 vs 20 = BitVec.ofNat 64 (384 * w) → ghosts m0 vs 21 = BitVec.ofNat 64 (384 * T) → ghosts m0 vs 22 = qs →
      Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines own C (ghosts m0 vs) k st.data
        { w0 with regs := [(.rcx, ParW.nextO), (.rax, .var 21), (.r13, .var 22), (.rbp, .reg .rbp)], stop := some (.at j), conds := [(.cmp .eq .W64 (.var 21) ParW.nextO, b)] } st1 →
      w0.dead = false → w0.call = false → j = (if b then 8344 else 8184) → Hold' lines (depth m0) own σ' st1.data → OwnSame own st.data.dmem st1.data.dmem → FrSame m0 wrA st.data.dmem st1.data.dmem →
      (∀ i < 36, FW m0 st1.data (msgO i) (xorAll (slotWord (foldView m0 qs T) m1.dmem i) (List.range w) ^^^ slotWord (foldView m0 qs T) m1.dmem i w).toNat) → Reaches s0 st1 → Eventually (step1 Host.exe) Q st1 := fun {C vs w0 b j} st1 g0 g1 g2 G hd hc hj P1 o1 f1 w1 s1 ↦ by
    obtain ⟨a1, a2, a3, -⟩ := (G.live hd).2.2.2.1
    have hb : b = decide (T = w + 1) := by
      have h : CmpOp.eq.apply .W64 (ghosts m0 vs 21) (ParW.nextO.eval (C.envAt k (ghosts m0 vs) st.data)) = b := G.conds.1
      rw [← h, vn g0, g1, cmp_eq (by omega) (by omega) rfl]
      exact decide_eq_decide.mpr (by omega)
    refine cont st1 (by rw [G.stop (.at j) rfl, hj, hb]; by_cases e : T = w + 1 <;> simp [e, eq_comm]) ⟨P1, a1.trans (vn g0), a2.trans g1, a3.trans g2, fun i hi ↦ ?_, A.frame.into f1 (by decide), A.same.trans o1⟩ s1
    rw [step i _ rfl]
    exact w1 i hi
  rcases tags w hw with ht | ht
  · -- The slot is empty.
    have ht : wordOf m1.dmem a 8 = 0 := ht
    let vs : List (BitVec 64) := [a, 0, BitVec.ofNat 64 (384 * w), BitVec.ofNat 64 (384 * T), qs]
    have hrs : ParW.skip.regions (ghosts m0 vs) = frameReg m0 :: [(a, 384)] := rfl
    have lf : ∀ st1 b j, Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines own ParW.skip (ghosts m0 vs) k st.data
        { regs := [(.rcx, ParW.nextO), (.rax, .var 21), (.r13, .var 22), (.rbp, .reg .rbp)], stop := some (.at j), conds := [(.cmp .eq .W64 (.var 21) ParW.nextO, b)] } st1 → j = (if b then 8344 else 8184) → Reaches s0 st1 → Hold' lines (depth m0) own σ' st1.data →
        OwnSame own st.data.dmem st1.data.dmem → Eventually (step1 Host.exe) Q st1 := fun st1 b j G hj s1 P1 o1 ↦ by
      have f1 : FrSame m0 [] st.data.dmem st1.data.dmem := (G.live rfl).2.1
      refine leaf (w0 := {}) st1 rfl rfl rfl G rfl rfl hj P1 o1 (f1.mono (by decide)) (fun i hi ↦ ?_) s1
      rw [slot i hi, ht, ite_eq_right (by decide), show ∀ v : BitVec 64, v ^^^ 0 = v from fun _ ↦ BitVec.xor_zero]
      exact f1.word rfl (msgO_lt i hi).1 (A.words i hi)
    refine A.hold.walk H hp ParW.skip_ok (bs := []) (bd := []) (fs := []) (ms := [⟨1, 0, 8, .lit 0⟩]) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact sa) (List.pairwise_singleton _ _) hpc ⟨A.rcx, A.rax, A.r13, trivial⟩ trivial (fun x hx ↦ ?_) trivial
      ⟨hal hrs rfl rfl, trivial⟩ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw x hx ↦ ?_) hs
      ⟨fun st1 G s1 hlv ↦ lf st1 true 8344 G rfl s1 (hlv rfl).1 (walk_same H A.hold.kept (fun _ ↦ fun h ↦ absurd rfl h) (hlv rfl).2), fun st1 G s1 hlv ↦ lf st1 false 8184 G rfl s1 (hlv rfl).1 (walk_same H A.hold.kept (fun _ ↦ fun h ↦ absurd rfl h) (hlv rfl).2), trivial⟩
    · rw [List.mem_singleton.mp hx]
      have h := mw 0 (by decide)
      rw [off0, ht] at h
      exact h
    · simp only [ParW.wTurn, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> cases hx
  · -- The slot has a message.
    have ht : wordOf m1.dmem a 8 = 1 := ht
    let v : Nat → BitVec 64 := fun i ↦ xorAll (slotWord (foldView m0 qs T) m1.dmem i) (List.range w)
    let z : Nat → BitVec 64 := fun i ↦ BitVec.ofNat 64 (wordOf m1.dmem (off a (8 + 8 * i)) 8)
    let vs : List (BitVec 64) := [a, 0, BitVec.ofNat 64 (384 * w), BitVec.ofNat 64 (384 * T), qs, 0, 0, 0, 0, 0, 0, 0] ++ ((List.range 36).map z ++ ([0, 0, 0, 0] ++ (List.range 36).map v))
    have g1 : ∀ i < 36, ghosts m0 vs (30 + i) = z i := fun i hi ↦ by
      rw [show 30 + i = 18 + (12 + i) by omega]
      refine ghosts_at ?_
      rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
      simp [hi]
    have g2 : ∀ i < 36, ghosts m0 vs (70 + i) = v i := fun i hi ↦ by
      rw [show 70 + i = 18 + (52 + i) by omega]
      refine ghosts_at ?_
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
      simp
      exact ⟨i, by rw [show 52 + i - 12 - 36 - 4 = i by omega]; exact List.getElem?_range hi, rfl⟩
    have hrs : ParW.add.regions (ghosts m0 vs) = frameReg m0 :: [(a, 384)] := rfl
    have lf : ∀ st1 b j, Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines own ParW.add (ghosts m0 vs) k st.data
        { ParW.wAdd with regs := [(.rcx, ParW.nextO), (.rax, .var 21), (.r13, .var 22), (.rbp, .reg .rbp)], stop := some (.at j), conds := [(.cmp .eq .W64 (.var 21) ParW.nextO, b)] } st1 → j = (if b then 8344 else 8184) → Reaches s0 st1 → Hold' lines (depth m0) own σ' st1.data →
        OwnSame own st.data.dmem st1.data.dmem → Eventually (step1 Host.exe) Q st1 := fun st1 b j G hj s1 P1 o1 ↦ by
      refine leaf (w0 := ParW.wAdd) st1 rfl rfl rfl G rfl rfl hj P1 o1 (G.live rfl).2.1 (fun i hi ↦ ?_) s1
      have := mem_of_allOf (G.live rfl).2.2.2.2.1 (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      have e : (Sym.bin .xor .W64 (.var (70 + i)) (.var (30 + i))).eval (ParW.add.envAt k (ghosts m0 vs) st.data) = v i ^^^ slotWord (foldView m0 qs T) m1.dmem i w := by
        show BinOp.apply .xor .W64 (ghosts m0 vs (70 + i)) (ghosts m0 vs (30 + i)) = _
        rw [g1 i hi, g2 i hi, Lin.xor_apply, slot i hi, ht, ite_eq_left (by decide)]
      dsimp only at this
      rwa [e] at this
    refine A.hold.walk H hp ParW.add_ok (bs := [(128, 16)]) (bd := []) (fs := (List.range 36).map fun w ↦ (msgO w, .var (70 + w))) (ms := ⟨1, 0, 8, .lit 1⟩ :: (List.range 36).map fun w ↦ ⟨1, 8 + 8 * w, 8, .var (30 + w)⟩)
      ⟨rfl, by rw [List.map_map]; rfl, (List.append_nil _).symm, by decide⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact sa) (List.pairwise_singleton _ _) hpc ⟨A.rcx, A.rax, A.r13, trivial⟩ (allOf_intro fun x hx ↦ ?_) (fun x hx ↦ ?_) trivial
      ⟨hal hrs rfl rfl, trivial⟩ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw x hx ↦ ?_) hs
      ⟨fun st1 G s1 hlv ↦ lf st1 true 8344 G rfl s1 (hlv rfl).1 (walk_same H A.hold.kept (fun _ ↦ fun h ↦ absurd rfl h) (hlv rfl).2), fun st1 G s1 hlv ↦ lf st1 false 8184 G rfl s1 (hlv rfl).1 (walk_same H A.hold.kept (fun _ ↦ fun h ↦ absurd rfl h) (hlv rfl).2), trivial⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi := List.mem_range.mp hi
      show FW m0 st.data (msgO i) (ghosts m0 vs (70 + i)).toNat
      rw [g2 i hi]
      exact A.words i hi
    · rcases List.mem_cons.mp hx with rfl | hx
      · have h := mw 0 (by decide)
        rw [off0, ht] at h
        exact h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have hi := List.mem_range.mp hi
        show ByteWord st.data.dmem (a + BitVec.ofNat 64 (8 + 8 * i)) 8 (ghosts m0 vs (30 + i))
        rw [g1 i hi]
        exact mw (8 + 8 * i) (by omega)
    · simp only [ParW.wTurn, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> cases hx

/-- **The loop over the slots.** -/
theorem sum_turns (H : Home') (hp : Placed productsCode k) (hq : (qs, 384 * T) ∈ own) (tags : TagsOk (foldView m0 qs T) m1.dmem)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 8344) → SumAt rt S σ T pool wp tb cell sc g m0 m1 own hold d0 lines qs σ' T st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    ∀ (r w : Nat) (st : MachineState), w + (r + 1) = T → SumAt rt S σ T pool wp tb cell sc g m0 m1 own hold d0 lines qs σ' w st.data → st.pc = Host.addrOf (k + 8184) → Reaches s0 st → Eventually (step1 Host.exe) Q st := by
  intro r
  induction r with
  | zero =>
    intro w st hw A hpc hs
    refine sum_turn H hp hq tags (by omega) A hpc hs fun st1 pc1 A1 s1 ↦ ?_
    have hw : w + 1 = T := hw
    rw [ite_eq_left hw] at pc1
    rw [hw] at A1
    exact cont st1 pc1 A1 s1
  | succ r ih =>
    intro w st hw A hpc hs
    refine sum_turn H hp hq tags (by omega) A hpc hs fun st1 pc1 A1 s1 ↦ ?_
    rw [ite_eq_right (by omega)] at pc1
    exact ih (w + 1) st1 (by omega) A1 pc1 s1

set_option maxHeartbeats 2000000 in
/-- **The vertical fold on more threads** (7685 to 8350). -/
theorem par_run (H : Home') (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (hp : Placed productsCode k) (hT : TablesAt m0 S productsRodata) (hVt : VtablesAt m0.dmem gkrVtables) (hpm : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hrun : VFoldRunIn VFold.groupEnc rt Sd cell) (hjob : VFoldJobSpec VFold.groupEnc rt Sd sc.off cell) (hbud : rt.budget ≤ Sd + drainFrame) (hSd : Sd + drainFrame + 3192 ≤ S) (hT52 : T < 2 ^ 52)
    (X : FoldCx ls eq q) (P : Hold' lines (depth m0) own σ' st.data) (ho : own = outBs q ++ rest) (hh : ∀ b ∈ hold, b ∈ rest) (hr : ∀ b ∈ foldB L W cs p cT, b ∈ rest) (F : FoldIn m0 L ls W eq c cs p cT (fun u ↦ (q u).ptr) st.data)
    (h2 : 2 ≤ (vfoldTasks (outN ls)).length) (hlen : (vfoldTasks (outN ls)).length < 2 ^ 62) (hpc : st.pc = Host.addrOf (k + 7685)) (r14 : reg st.data .r14 = BitVec.ofNat 64 (vfoldTasks (outN ls)).length)
    (hw : ∀ i < 7, FW m0 st.data (2128 + 8 * i) (gf m0 (envO.getD i 0)).toNat) (w72 : FW m0 st.data 72 (it).toNat) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ'' lines', st'.pc = Host.addrOf (k + 8350) → Hold' lines' (depth m0) own σ'' st'.data → FoldDone m0 ls c eq q (vfoldTasks (outN ls)).length st'.data → FrSame m0 wrQ st.data.dmem st'.data.dmem → OwnSame rest st.data.dmem st'.data.dmem → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have inr : ∀ b ∈ rest, b ∈ own := fun b hb ↦ ho ▸ List.mem_append_right _ hb
  refine slots_run H hp hpm hSr hT52 (fun b hb ↦ inr b (hh b hb)) P hpc r14 hs stop fun st1 σ1 qs p0 e0 hpe h1 _ pc1 P1 a13 a14 C1 w96 w128 w160 w224 w2448 f1 o1 s1 ↦ ?_
  have perm : (outBs q ++ (qs, 384 * T) :: rest).Perm ((qs, 384 * T) :: own) := ho ▸ List.perm_middle
  have hq1 : (qs, 384 * T) ∈ (qs, 384 * T) :: own := List.mem_cons_self
  have hwq : qs.toNat + 384 * T < 2 ^ 64 := (own_live P1.kept hq1).2.2.2.2.2
  have w72' : FW m0 st1.data 72 (it).toNat := f1.word rfl (by decide) w72
  -- The job's words.
  let vs : List (BitVec 64) := [it, 0, 0, 0, 0, qs, BitVec.ofNat 64 (vfoldTasks (outN ls)).length, 0, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 T]
  have hrs : ParW.job.regions (ghosts m0 vs) = frameReg m0 :: [(it, 1)] := rfl
  have it0 : (Sym.ptr 1 0).eval (ParW.job.envAt k (ghosts m0 vs) st1.data) = it := ptr0 (i := 0) hrs rfl
  refine P1.walk H hp ParW.job_ok (bs := []) (bd := []) (fs := [(128, .var 32), (72, .ptr 1 0)]) (ms := [⟨1, 0, 1, .lit 0⟩]) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact task_seen H P1.kept) (List.pairwise_singleton _ _) pc1 ⟨a13, a14, trivial⟩
    ⟨by show FW m0 _ _ (BitVec.ofNat 64 T).toNat; rw [nat64 (by omega)]; exact w128, by show FW m0 _ _ ((Sym.ptr 1 0).eval _).toNat; rw [it0]; exact w72', trivial⟩ (fun x hx ↦ ?_) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw x hx ↦ by rw [List.mem_singleton.mp hw] at hx; cases hx) s1
    ⟨fun st2 G2 s2 hlv2 ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hx]
    show ByteWord st1.data.dmem (it + 0#64) 1 _
    rw [BitVec.add_zero]
    exact ByteWord.of P1.kept.inTask rfl
  obtain ⟨P2, m2⟩ := hlv2 rfl
  obtain ⟨-, f2, -, r2, x2, -⟩ := G2.live rfl
  replace f2 : FrSame m0 [(672, 696), (1680, 1696)] st1.data.dmem st2.data.dmem := f2
  obtain ⟨b1, -, b2, b3, -⟩ := r2
  obtain ⟨y1, y2, y3, y4, y5, -⟩ := x2
  have o2 : OwnSame ((qs, 384 * T) :: own) st1.data.dmem st2.data.dmem := walk_same H P1.kept (fun _ ↦ fun h ↦ absurd rfl h) m2
  replace y3 : FW m0 st2.data 688 (BitVec.ofNat 64 T).toNat := y3
  rw [nat64 (by omega)] at y3
  have y4' : FW m0 st2.data 1680 (gf m0 672).toNat := frame_ptr H hrs 672 ▸ y4
  have y5' : FW m0 st2.data 1688 (gf m0 2448).toNat := frame_ptr H hrs 2448 ▸ y5
  have f12 : FrSame m0 wrQ st.data.dmem st2.data.dmem := (f1.mono (by decide)).into f2 (by decide)
  have o12 : OwnSame rest st.data.dmem st2.data.dmem := (o1.sub inr).trans (o2.sub fun b hb ↦ List.mem_cons_of_mem _ (inr b hb))
  have F2 := F.keep f12 (by decide) (o12.sub hr)
  -- The dispatch.
  refine fold_disp H hC hp hT hVt hd hrun hjob hbud hSd X (P2.perm perm) rfl hh hr (G2.stop _ rfl) (b1.trans it0) b3 b2 rfl h2 hlen ⟨⟨y4', y5'⟩, ⟨y1, y2, y3⟩, f2.word rfl (by decide) w2448⟩ F2
    (fun i hi ↦ f12.word ((by decide : ∀ i < 7, clear wrQ (2128 + 8 * i) = true) i hi) (by omega) (hw i hi)) (cleared_keep hwq (Nat.le_refl _) C1 fun x hx _ ↦ o2 _ hq1 x hx) s2 fun st3 u σ3 l3 pc3 tw3 iso3 P3 f3 o3 c13 D s3 ↦ ?_
  have w3 : ∀ {o v : Nat}, clear [(672, 696), (1680, 1696)] o = true → clear (siteRanges verticalSite) o = true → o + 8 ≤ 3072 → FW m0 st1.data o v → FW m0 u o v := fun h1 h2 ho h ↦ f3.word h2 ho (f2.word h1 ho h)
  refine fold_ran H hp pc3 tw3 iso3 P3 (w3 rfl (by decide) (by decide) w72') s3 fun st4 pc4 P4 f4 q4 d13 s4 ↦ ?_
  have w4 : ∀ {o v : Nat}, clear [(672, 696), (1680, 1696)] o = true → clear (siteRanges verticalSite) o = true → o + 8 ≤ 3072 → FW m0 st1.data o v → FW m0 st4.data o v := fun h1 h2 ho h ↦ f4.word rfl ho (w3 h1 h2 ho h)
  have inb : ∀ {b}, b ∈ outBs q ++ (qs, 384 * T) :: rest → ∀ x, InRange b.1 b.2 x → st4.data.dmem.get? x = u.dmem.get? x := fun hb x hx ↦ q4 x (P3.kept.own_stk H hb hx)
  have hqm : (qs, 384 * T) ∈ outBs q ++ (qs, 384 * T) :: rest := List.mem_append_right _ List.mem_cons_self
  -- The sums start at zero.
  let vs4 : List (BitVec 64) := [0, 0] ++ List.replicate 10 0 ++ [BitVec.ofNat 64 p0, BitVec.ofNat 64 e0, BitVec.ofNat 64 T]
  have hrs4 : ParW.zeros.regions (ghosts m0 vs4) = frameReg m0 :: [] := rfl
  refine P4.walk H hp ParW.zeros_ok (bs := []) (bd := []) (fs := [(128, .var 32), (160, .var 30), (224, .var 31)]) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs4 (fun _ h ↦ by cases h) .nil pc4 trivial
    ⟨by show FW m0 _ _ (BitVec.ofNat 64 T).toNat; rw [nat64 (by omega)]; exact w4 rfl (by decide) (by decide) w128, by show FW m0 _ _ (BitVec.ofNat 64 p0).toNat; rw [nat64 (by omega)]; exact w4 rfl (by decide) (by decide) w160,
      by show FW m0 _ _ (BitVec.ofNat 64 e0).toNat; rw [nat64 (by omega)]; exact w4 rfl (by decide) (by decide) w224, trivial⟩ (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw x hx ↦ ?_) s4
    ⟨fun st5 G5 _ _ ↦ ?_, fun st5 G5 s5 hlv5 ↦ ?_, trivial⟩
  · simp only [ParW.wZeros, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hx
  · exfalso
    have := of_decide_eq_true (is_zero (n := T) rfl (by omega) G5.conds.1).symm
    omega
  obtain ⟨P5, m5⟩ := hlv5 rfl
  obtain ⟨-, f5, -, r5, x5, -⟩ := G5.live rfl
  replace f5 : FrSame m0 wrM st4.data.dmem st5.data.dmem := f5
  obtain ⟨d1, d2, -, d3, -⟩ := r5
  have o5 : OwnSame (outBs q ++ (qs, 384 * T) :: rest) st4.data.dmem st5.data.dmem := walk_same H P4.kept (fun _ ↦ fun h ↦ absurd rfl h) m5
  have v384 : ∀ {v x : Nat}, ghosts m0 vs4 v = BitVec.ofNat 64 x → (ParW.x384 v).eval (ParW.zeros.envAt k (ghosts m0 vs4) st4.data) = BitVec.ofNat 64 (384 * x) := fun {v x} h ↦ by
    show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (ghosts m0 vs4 v) (BinOp.apply .mul .W64 (ghosts m0 vs4 v) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 7) = _
    rw [h, Lin.mul_apply, ← BitVec.ofNat_mul, Lin.add_apply, ← BitVec.ofNat_add, Round.shl_apply _ (by decide), BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 7 = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_mul]
    congr 1
    omega
  have d1' : reg st5.data .rax = BitVec.ofNat 64 (384 * T) := by
    refine d1.trans ?_
    show BinOp.apply .add .W64 ((ParW.x384 31).eval (ParW.zeros.envAt k (ghosts m0 vs4) st4.data)) ((ParW.x384 30).eval (ParW.zeros.envAt k (ghosts m0 vs4) st4.data)) = _
    rw [v384 (x := e0) rfl, v384 (x := p0) rfl, Lin.add_apply, ← BitVec.ofNat_add]
    congr 1
    omega
  have u5 : ∀ {b}, b ∈ outBs q ++ (qs, 384 * T) :: rest → ∀ x, InRange b.1 b.2 x → st5.data.dmem.get? x = u.dmem.get? x := fun hb x hx ↦ (o5 _ hb x hx).trans (inb hb x hx)
  have tag5 : ∀ {w : Nat}, w < T → ∀ x, InRange ((foldView m0 qs T).slot w) (8 + 24 * 12) x → st5.data.dmem.get? x = u.dmem.get? x := fun hw x hx ↦ u5 hqm x (SlotView.slotB_in (y := foldView m0 qs T) (by decide : 8 + 24 * 12 ≤ 384) hw hx)
  have tags : TagsOk (foldView m0 qs T) st5.data.dmem := fun w hw ↦ by
    rw [wordOf_congr fun i hi ↦ tag5 hw _ (inRange_lt' (by omega))]
    exact D.tags w hw
  refine sum_turns H hp hqm tags (fun st6 pc6 A6 s6 ↦ ?_) (T - 1) 0 st5 (by omega) ⟨P5, d2, d1', d3.trans (d13.trans c13), fun i hi ↦ ?_, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩ (G5.stop _ rfl) s5
  swap
  · have := mem_of_allOf x5 (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    exact this
  -- The slots are freed.
  have hfS : "free" ∈ runtimeSyms := by decide
  let vs6 : List (BitVec 64) := [gotAddr "free", 0, 0, 0, qs, 0, 0, 0, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 T]
  have hrs6 : ParW.done.regions (ghosts m0 vs6) = frameReg m0 :: [(gotAddr "free", 8)] := rfl
  refine A6.hold.walk H hp ParW.done_ok (bs := []) (bd := []) (fs := [(96, .var 32)]) (ms := [⟨1, 0, 8, .label "free"⟩]) ⟨rfl, rfl, rfl, rfl⟩ hrs6 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H A6.hold.kept hfS) (List.pairwise_singleton _ _) pc6 ⟨A6.r13, trivial⟩
    ⟨by show FW m0 _ _ (BitVec.ofNat 64 T).toNat; rw [nat64 (by omega)]; exact A6.frame.word (by decide) (by decide) (f5.word (by decide) (by decide) (w4 rfl (by decide) (by decide) w96)), trivial⟩ (fun x hx ↦ ?_) ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (c := (0, 0)) (.inl rfl) (fun w hw x hx ↦ ?_) s6 ⟨fun st7 G7 _ _ ↦ ?_, fun st7 G7 s7 hlv7 ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hx]
    show ByteWord st6.data.dmem (gotAddr "free" + 0#64) 8 _
    rw [BitVec.add_zero]
    exact got_label A6.hold.kept hfS
  · simp only [ParW.wDone, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hx
  · exfalso
    have := of_decide_eq_true (is_zero (n := T) rfl (by omega) G7.conds.1).symm
    omega
  obtain ⟨P7, m7⟩ := hlv7 rfl
  obtain ⟨-, f7, -, r7, -⟩ := G7.live rfl
  replace f7 : FrSame m0 [] st6.data.dmem st7.data.dmem := f7
  have o7 : OwnSame (outBs q ++ (qs, 384 * T) :: rest) st6.data.dmem st7.data.dmem := walk_same H A6.hold.kept (fun _ ↦ fun h ↦ absurd rfl h) m7
  obtain ⟨g1, g2⟩ := G7.stop _ rfl
  have nq : (qs, 384 * T) ∉ own := (List.nodup_cons.mp (own_nodup P1.kept)).1
  refine Hold.free (c := (qs, 384 * T)) (own := own) H hfree hSr (P7.perm perm.symm) (fun h ↦ nq (inr _ (hh _ h))) g1 r7.1 s7 fun st8 σ8 P8 A8 ↦ ?_
  have ino : ∀ {b}, b ∈ own → b ∈ outBs q ++ (qs, 384 * T) :: rest := fun hb ↦ perm.symm.subset (List.mem_cons_of_mem _ hb)
  have o8 : OwnSame own u.dmem st8.data.dmem := fun b hb x hx ↦ (A8.blocks b hb x hx).trans ((o7 b (ino hb) x hx).trans ((A6.same b (ino hb) x hx).trans (u5 (ino hb) x hx)))
  have f78 : FrSame m0 [] st6.data.dmem st8.data.dmem := f7.into A8.frame (by decide)
  refine cont st8 σ8 l3 (A8.pc.trans g2) P8 ⟨fun i hi ↦ ?_, fun w hw ↦ ?_⟩ (((((f12.into f3 (by decide)).into f4 (by decide)).into f5 (by decide)).into A6.frame (by decide)).into f78 (by decide)) ((o12.trans o3).trans (o8.sub inr)) A8.reach
  · obtain ⟨-, -, O, -, x4⟩ := X.outs (c := c) P.kept ho ⟨0, 0, 0, 0, 0, 0, 0, 12⟩ rfl
    refine wrote_keep (D.groups i hi) fun x hx ↦ ?_
    obtain ⟨b, hb, hx'⟩ := x4 x (O.inW i hi x hx)
    exact o8 b (ho ▸ List.mem_append_left _ hb) x hx'
  · rw [← D.sums w hw]
    have e : ∀ s ∈ List.range T, slotWord (foldView m0 qs T) u.dmem w s = slotWord (foldView m0 qs T) st5.data.dmem w s := fun s hs ↦ by
      rw [slotWord, slotWord, SlotView.vals_congr fun p hp ↦ (tag5 (List.mem_range.mp hs) p hp).symm]
    rw [xorAll_congr e]
    exact f78.word rfl (msgO_lt w hw).1 (A6.words w hw)

end

end

#guard_axioms par_run

end ProverAsm.Bus.X64.Products.Vert
