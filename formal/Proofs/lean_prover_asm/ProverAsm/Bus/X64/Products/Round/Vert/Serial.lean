module

public import ProverAsm.Bus.X64.Products.Round.Vert.FoldCall
public import ProverAsm.Bus.X64.Products.Round.Vert.SerCuts
public import ProverAsm.Bus.X64.Products.Slots.Sum
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Heavy

/-!
# The vertical fold on one thread

`serial_run`: from 7718 to 8350: the tasks run one after the other on the stack of the function. All groups are written, and the messages' words are the sums over the tasks (`FoldDone`).
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build
open ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Two (allOf_intro)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The ranges that the fold itself writes, on one thread or on more. -/
def wrS : List (Nat × Nat) := [(128, 144), (672, 960), (1344, 1400)] ++ wrM

/-- **The first `n` tasks are done**: their groups are written and the messages' words are their sums. -/
structure FoldDone (m0 : MachineData) (ls : Fin 3 → Layer) (c : E) (eq : SplitEq) (q : Nat → Buf) (n : Nat) (m : MachineData) : Prop where
  groups : ∀ i < n, Wrote ls c q m.dmem i
  words : ∀ w < 36, FW m0 m (msgO w) (xorAll (fun i ↦ accW (flatV ls c eq i) w) (List.range n)).toNat

end

public section

theorem ghosts_at {m0 : MachineData} {vs : List (BitVec 64)} {j : Nat} {v : BitVec 64} (h : vs[j]? = some v) : ghosts m0 vs (18 + j) = v := by
  rw [ghosts, ite_eq_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, h]
  rfl

/-- The words of scalars in the frame. -/
theorem es_word {m0 m : MachineData} {o : Nat} {xs : List E} (h : EsAt m.dmem (gf m0 o) xs) {w : Nat} (hw : w < 3 * xs.length) : FW m0 m (o + 8 * w) (accW xs w).toNat := by
  have hl : w / 3 < xs.length := by omega
  have h1 := Round.limb_word (Round.es_one h hl) ⟨w % 3, Nat.mod_lt _ (by decide)⟩
  rw [off, off, ← gf_add, ← gf_add, show o + 24 * (w / 3) + 8 * (w % 3) = o + 8 * w by omega] at h1
  have e : accW xs w = Round.limbWord xs[w / 3] ⟨w % 3, Nat.mod_lt _ (by decide)⟩ := by rw [accW, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl
  rw [e]
  exact h1.word

theorem msgO_lt : ∀ w < 36, msgO w + 8 ≤ 3072 ∧ clear [(672, 960)] (msgO w) = true ∧ clear [(1344, 1400)] (msgO w) = true ∧ clear [(128, 144)] (msgO w) = true := by decide

/-- A task's groups stay where the other tasks' bytes alone change. -/
theorem wrote_keep {ls : Fin 3 → Layer} {c : E} {q : Nat → Buf} {d d' : DataMem} {i : Nat} (h : Wrote ls c q d i) (hs : ∀ x, InRegions (taskO ls q i) x → d'.get? x = d.get? x) : Wrote ls c q d' i := fun j hj a ha ↦
  (hs _ ⟨_, List.mem_map.mpr ⟨j, hj, rfl⟩, inRange_lt' (by rw [VFold.groupEnc.length] at ha; exact ha)⟩).trans (h j hj a ha)

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 m1 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {own hold rest : List (BitVec 64 × Nat)} {d0 : DataMem} {ls : Fin 3 → Layer} {c : E} {eq : SplitEq} {q : Nat → Buf} {L : Fin 3 → TreeBufs} {W : EqBufs} {cs : Nat → Buf} {p : BitVec 64} {cT : Nat}

local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
local notation "Hold'" => Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines

/-- **The state between two tasks**, since the memory of `m1`, with `n` tasks done. -/
structure SerAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 m1 : MachineData) (own hold rest : List (BitVec 64 × Nat)) (d0 : DataMem) (lines : Nat → BitVec 64 × Nat)
    (ls : Fin 3 → Layer) (c : E) (eq : SplitEq) (q : Nat → Buf) (σ' : RtState) (n : Nat) (m : MachineData) : Prop where
  hold : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0) own σ' m
  rbx : reg m .rbx = BitVec.ofNat 64 n
  r14 : reg m .r14 = BitVec.ofNat 64 (vfoldTasks (outN ls)).length
  done : FoldDone m0 ls c eq q n m
  env : ∀ i < 7, FW m0 m (1344 + 8 * i) (gf m0 (envO.getD i 0)).toNat
  frame : FrSame m0 wrS m1.dmem m.dmem
  same : OwnSame rest m1.dmem m.dmem

set_option maxHeartbeats 2000000 in
/-- **One task** (7774 to 7774 or 8350). -/
theorem ser_turn (H : Home') (hp : Placed productsCode k) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions productsRodata)) (hT : TablesAt m0 S productsRodata) (hsp : VFoldSpec VFold.groupEnc rt Sr) (hSr : Sr + 3184 ≤ S)
    (X : FoldCx ls eq q) (ho : own = outBs q ++ rest) (hh : ∀ b ∈ hold, b ∈ rest) (hr : ∀ b ∈ foldB L W cs p cT, b ∈ rest) (F : FoldIn m0 L ls W eq c cs p cT (fun u ↦ (q u).ptr) m1) (hlen : (vfoldTasks (outN ls)).length < 2 ^ 63) {n : Nat}
    (hn : n < (vfoldTasks (outN ls)).length) (A : SerAt rt S σ T pool wp tb cell sc g m0 m1 own hold rest d0 lines ls c eq q σ' n st.data) (hpc : st.pc = Host.addrOf (k + 7774)) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + if n + 1 = (vfoldTasks (outN ls)).length then 8350 else 7774) → SerAt rt S σ T pool wp tb cell sc g m0 m1 own hold rest d0 lines ls c eq q σ' (n + 1) st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  generalize hN : (vfoldTasks (outN ls)).length = N at hn hlen cont
  obtain ⟨-, -, O, x3, -⟩ := X.outs (c := c) A.hold.kept ho ⟨0, 0, 0, 0, 0, 0, 0, 12⟩ rfl
  have hN' : (vfoldTasks (vNOut (inps ls))).length = N := hN
  rw [hN'] at O x3
  have inr : ∀ b ∈ rest, b ∈ own := fun b hb ↦ ho ▸ List.mem_append_right _ hb
  -- The call.
  let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 n, BitVec.ofNat 64 N]
  have hrs : serC.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  refine A.hold.walk H hp serC_ok (bs := []) (bd := []) (fs := []) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil hpc ⟨A.rbx, A.r14.trans (by rw [hN]; rfl), trivial⟩ trivial (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (c := (0, 0)) (.inl rfl) (fun w hw x hx ↦ by rw [List.mem_singleton.mp hw] at hx; cases hx) hs ⟨fun st1 G s1 hlv ↦ ?_, trivial⟩
  obtain ⟨P1, m1'⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, -⟩ := G.live rfl
  replace f1 : FrSame m0 [] st.data.dmem st1.data.dmem := f1
  obtain ⟨-, a1, a2, a3, a4, a5, -⟩ := r1
  obtain ⟨g1, g2⟩ := G.stop _ rfl
  have o1 : OwnSame own st.data.dmem st1.data.dmem := walk_same H A.hold.kept (fun _ ↦ fun h ↦ absurd rfl h) m1'
  have F1 : FoldIn m0 L ls W eq c cs p cT (fun u ↦ (q u).ptr) st1.data := F.keep (A.frame.into f1 (by decide)) (by decide) ((A.same.trans (o1.sub inr)).sub hr)
  refine fold_call H Rt hT hsp hSr X P1 ho hh hr F1 (o := 1344) (.inr rfl) (fun i hi ↦ f1.word rfl (by omega) (A.env i hi)) (i := n) (by rw [hN]; exact hn) g1 (a1.trans (frame_ptr H hrs 672)) (a2.trans (frame_ptr H hrs 1344))
    (by rw [a3]; exact nat64 (by omega)) s1 fun st2 P2 B es wr same ↦ ?_
  -- Its messages are added.
  let acc : Nat → BitVec 64 := fun w ↦ xorAll (fun i ↦ accW (flatV ls c eq i) w) (List.range n)
  let vs2 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 n, BitVec.ofNat 64 N] ++ ((List.range 36).map acc ++ (List.range 36).map fun w ↦ accW (flatV ls c eq n) w)
  have gh1 : ∀ w < 36, ghosts m0 vs2 (22 + w) = acc w := fun w hw ↦ by
    rw [show 22 + w = 18 + (4 + w) by omega]
    refine ghosts_at ?_
    rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
    simp [hw]
  have gh2 : ∀ w < 36, ghosts m0 vs2 (58 + w) = accW (flatV ls c eq n) w := fun w hw ↦ by
    rw [show 58 + w = 18 + (40 + w) by omega]
    refine ghosts_at ?_
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
    simp
    exact ⟨w, by rw [show 40 + w - 4 - 36 = w by omega]; exact List.getElem?_range hw, rfl⟩
  have hrs2 : serR.regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
  have f12 : FrSame m0 [(672, 960)] st.data.dmem st2.data.dmem := (f1.mono (by decide)).into B.frame (by decide)
  have vb : (Sym.bin .add .W64 (.var 20) (.lit 1)).eval (serR.envAt k (ghosts m0 vs2) st2.data) = BitVec.ofNat 64 (n + 1) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = _
    rw [Lin.add_apply, ← BitVec.ofNat_add]
  have leaf : ∀ st3 b i, Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines own serR (ghosts m0 vs2) k st2.data
      { regs := [(.rbp, .reg .rbp), (.rbx, .bin .add .W64 (.var 20) (.lit 1)), (.r14, .var 21)], wr := (128, 144) :: wrM, words := (List.range 36).map fun i ↦ (msgO i, .bin .xor .W64 (.var (22 + i)) (.var (58 + i)))
        stop := some (.at i), conds := [(.not (.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 20) (.lit 1))), b)] } st3 → i = (if b then 7774 else 8350) → Reaches s0 st3 → Hold' (depth m0) own σ' st3.data → OwnSame own st2.data.dmem st3.data.dmem →
      Eventually (step1 Host.exe) Q st3 := fun st3 b i G3 hi s3 P3 o3 ↦ by
    obtain ⟨-, f3, -, r3, w3, -⟩ := G3.live rfl
    replace f3 : FrSame m0 ((128, 144) :: wrM) st2.data.dmem st3.data.dmem := f3
    obtain ⟨-, b1, b2, -⟩ := r3
    have hb : b = !decide (N = n + 1) := by
      have h : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 N) ((Sym.bin .add .W64 (.var 20) (.lit 1)).eval (serR.envAt k (ghosts m0 vs2) st2.data))) = b := G3.conds.1
      rw [← h, vb, cmp_eq (by omega) (by omega) rfl]
    have f13 : FrSame m0 wrS st.data.dmem st3.data.dmem := (f12.mono (by decide)).into f3 (by decide)
    refine cont st3 (by rw [G3.stop _ rfl, hi, hb]; by_cases e : N = n + 1 <;> simp [e, eq_comm]) ⟨P3, b1.trans vb, b2.trans (by rw [hN]; rfl), ⟨fun i hi ↦ ?_, fun w hw ↦ ?_⟩, fun i hi ↦ ?_, A.frame.into f13 (by decide),
      (A.same.trans (o1.sub inr)).trans (B.blocks.trans (o3.sub inr))⟩ s3
    · -- The groups.
      have inq : ∀ i < N, ∀ x, InRegions (taskO ls q i) x → ∃ b ∈ own, InRange b.1 b.2 x := fun i hi x hx ↦ by
        obtain ⟨t, ht⟩ := O.inW i hi x hx
        obtain ⟨-, -, -, -, x4⟩ := X.outs (c := c) A.hold.kept ho ⟨0, 0, 0, 0, 0, 0, 0, 12⟩ rfl
        obtain ⟨b, hb, h⟩ := x4 x ⟨t, ht⟩
        exact ⟨b, ho ▸ List.mem_append_left _ hb, h⟩
      have last : ∀ i < N, Wrote ls c q st2.data.dmem i → Wrote ls c q st3.data.dmem i := fun i hi h ↦ wrote_keep h fun x hx ↦ let ⟨b, hb, hx'⟩ := inq i hi x hx; o3 b hb x hx'
      by_cases e : i = n
      · subst e
        exact last i hn wr
      · refine last i (by omega) (wrote_keep (A.done.groups i (by omega)) fun x hx ↦ ?_)
        obtain ⟨b, hb, hx'⟩ := inq i (by omega) x hx
        exact (same b hb x hx' (x3 i (by omega) n hn e x hx)).trans (o1 b hb x hx')
    · have := mem_of_allOf w3 (List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩)
      have e : (Sym.bin .xor .W64 (.var (22 + w)) (.var (58 + w))).eval (serR.envAt k (ghosts m0 vs2) st2.data) = xorAll (fun i ↦ accW (flatV ls c eq i) w) (List.range (n + 1)) := by
        show BinOp.apply .xor .W64 (ghosts m0 vs2 (22 + w)) (ghosts m0 vs2 (58 + w)) = _
        rw [gh1 w hw, gh2 w hw, Lin.xor_apply, List.range_succ, xorAll_append, xorAll_cons, show xorAll (fun i ↦ accW (flatV ls c eq i) w) [] = 0 from rfl]
        congr 1
        exact BitVec.xor_zero.symm
      dsimp only at this
      rwa [e] at this
    · exact f3.word ((by decide : ∀ i < 7, clear ((128, 144) :: wrM) (1344 + 8 * i) = true) i hi) (by omega) (f12.word ((by decide : ∀ i < 7, clear [(672, 960)] (1344 + 8 * i) = true) i hi) (by omega) (A.env i hi))
  refine P2.walk H hp serR_ok (bs := [(128, 16)]) (bd := []) (fs := ((List.range 36).map fun i ↦ (msgO i, .var (22 + i))) ++ (List.range 36).map fun i ↦ (672 + 8 * i, .var (58 + i))) (ms := []) ⟨rfl, by rw [List.append_nil, List.map_append, List.map_map, List.map_map]; rfl, (List.append_nil _).symm, by decide⟩ hrs2
    (fun _ h ↦ by cases h) .nil (B.pc.trans g2) ⟨(B.regs .rbx rfl).trans a4, (B.regs .r14 rfl).trans a5, trivial⟩ (allOf_intro fun x hx ↦ ?_) (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw x hx ↦ ?_) B.reach
    ⟨fun st3 G3 s3 hlv ↦ leaf st3 true 7774 G3 rfl s3 (hlv rfl).1 (walk_same H P2.kept (fun _ ↦ fun h ↦ absurd rfl h) (hlv rfl).2), fun st3 G3 s3 hlv ↦ leaf st3 false 8350 G3 rfl s3 (hlv rfl).1 (walk_same H P2.kept (fun _ ↦ fun h ↦ absurd rfl h) (hlv rfl).2), trivial⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      have hw := List.mem_range.mp hw
      show FW m0 st2.data (msgO w) (ghosts m0 vs2 (22 + w)).toNat
      rw [gh1 w hw]
      exact f12.word (msgO_lt w hw).2.1 (msgO_lt w hw).1 (A.done.words w hw)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      have hw := List.mem_range.mp hw
      show FW m0 st2.data (672 + 8 * w) (ghosts m0 vs2 (58 + w)).toNat
      rw [gh2 w hw]
      exact es_word es (by rw [flatV_len]; omega)
  · simp only [wSerR, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hx

/-- **The loop over the tasks.** -/
theorem ser_turns (H : Home') (hp : Placed productsCode k) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions productsRodata)) (hT : TablesAt m0 S productsRodata) (hsp : VFoldSpec VFold.groupEnc rt Sr) (hSr : Sr + 3184 ≤ S)
    (X : FoldCx ls eq q) (ho : own = outBs q ++ rest) (hh : ∀ b ∈ hold, b ∈ rest) (hr : ∀ b ∈ foldB L W cs p cT, b ∈ rest) (F : FoldIn m0 L ls W eq c cs p cT (fun u ↦ (q u).ptr) m1) (hlen : (vfoldTasks (outN ls)).length < 2 ^ 63)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 8350) → SerAt rt S σ T pool wp tb cell sc g m0 m1 own hold rest d0 lines ls c eq q σ' (vfoldTasks (outN ls)).length st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    ∀ (r n : Nat) (st : MachineState), n + (r + 1) = (vfoldTasks (outN ls)).length → SerAt rt S σ T pool wp tb cell sc g m0 m1 own hold rest d0 lines ls c eq q σ' n st.data → st.pc = Host.addrOf (k + 7774) → Reaches s0 st → Eventually (step1 Host.exe) Q st := by
  intro r
  induction r with
  | zero =>
    intro n st hn A hpc hs
    refine ser_turn H hp Rt hT hsp hSr X ho hh hr F hlen (by omega) A hpc hs fun st1 pc1 A1 s1 ↦ ?_
    have hn : n + 1 = (vfoldTasks (outN ls)).length := hn
    rw [ite_eq_left hn] at pc1
    rw [hn] at A1
    exact cont st1 pc1 A1 s1
  | succ r ih =>
    intro n st hn A hpc hs
    refine ser_turn H hp Rt hT hsp hSr X ho hh hr F hlen (by omega) A hpc hs fun st1 pc1 A1 s1 ↦ ?_
    rw [ite_eq_right (by omega)] at pc1
    exact ih (n + 1) st1 (by omega) A1 pc1 s1

set_option maxHeartbeats 1000000 in
/-- **The vertical fold on one thread** (7718 to 8350). -/
theorem serial_run (H : Home') (hp : Placed productsCode k) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions productsRodata)) (hT : TablesAt m0 S productsRodata) (hsp : VFoldSpec VFold.groupEnc rt Sr) (hSr : Sr + 3184 ≤ S)
    (X : FoldCx ls eq q) (P : Hold' (depth m0) own σ' st.data) (ho : own = outBs q ++ rest) (hh : ∀ b ∈ hold, b ∈ rest) (hr : ∀ b ∈ foldB L W cs p cT, b ∈ rest) (F : FoldIn m0 L ls W eq c cs p cT (fun u ↦ (q u).ptr) st.data)
    (h0 : 0 < (vfoldTasks (outN ls)).length) (hlen : (vfoldTasks (outN ls)).length < 2 ^ 63) (hpc : st.pc = Host.addrOf (k + 7718)) (r14 : reg st.data .r14 = BitVec.ofNat 64 (vfoldTasks (outN ls)).length)
    (hw : ∀ i < 7, FW m0 st.data (2128 + 8 * i) (gf m0 (envO.getD i 0)).toNat) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 8350) → Hold' (depth m0) own σ' st'.data → FoldDone m0 ls c eq q (vfoldTasks (outN ls)).length st'.data → FrSame m0 wrS st.data.dmem st'.data.dmem → OwnSame rest st.data.dmem st'.data.dmem → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 (vfoldTasks (outN ls)).length, gf m0 648, gf m0 1728, gf m0 1416, gf m0 992, gf m0 1216, gf m0 1472, gf m0 2312]
  have hrs : ser0.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  have ge : ∀ i < 7, ghosts m0 vs (21 + i) = gf m0 (envO.getD i 0) := fun i hi ↦ by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  refine P.walk H hp ser0_ok (bs := []) (bd := []) (fs := (List.range 7).map fun i ↦ (2128 + 8 * i, .var (21 + i))) (ms := []) ⟨rfl, by rw [List.append_nil, List.map_map]; rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil hpc ⟨r14, trivial⟩ (allOf_intro fun x hx ↦ ?_)
    (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw x hx ↦ ?_) hs ⟨fun st1 G _ _ ↦ ?_, fun st1 G s1 hlv ↦ ?_, trivial⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi := List.mem_range.mp hi
    show FW m0 st.data (2128 + 8 * i) (ghosts m0 vs (21 + i)).toNat
    rw [ge i hi]
    exact hw i hi
  · simp only [wSer0, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hx
  · exfalso
    have hc : (zero (.var 20)).eval (ser0.envAt k (ghosts m0 vs) st.data) = true := G.conds.1
    rw [zero_nat (n := (vfoldTasks (outN ls)).length) rfl (by omega), decide_eq_false (by omega)] at hc
    exact absurd hc (by decide)
  obtain ⟨P1, m1'⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
  replace f1 : FrSame m0 ((1344, 1400) :: wrM) st.data.dmem st1.data.dmem := f1
  obtain ⟨-, a1, a2, -⟩ := r1
  replace a1 : reg st1.data .rbx = BitVec.ofNat 64 0 := a1
  replace a2 : reg st1.data .r14 = BitVec.ofNat 64 (vfoldTasks (outN ls)).length := a2
  have o1 : OwnSame own st.data.dmem st1.data.dmem := walk_same H P.kept (fun _ ↦ fun h ↦ absurd rfl h) m1'
  refine ser_turns H hp Rt hT hsp hSr X ho hh hr F hlen (fun st2 pc2 A2 s2 ↦ cont st2 pc2 A2.hold A2.done A2.frame A2.same s2) ((vfoldTasks (outN ls)).length - 1) 0 st1 (by omega)
    ⟨P1, a1, a2, ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun w hw ↦ ?_⟩, fun i hi ↦ ?_, f1.mono (by decide), o1.sub fun b hb ↦ ho ▸ List.mem_append_right _ hb⟩ (G.stop _ rfl) s1
  · have := mem_of_allOf w1 (List.mem_append_right _ (List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩))
    dsimp only at this
    rw [List.range_zero, show xorAll (fun i ↦ accW (flatV ls c eq i) w) [] = BitVec.ofNat 64 0 from rfl]
    exact this
  · have := mem_of_allOf w1 (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    have e : (Sym.var (21 + i)).eval (ser0.envAt k (ghosts m0 vs) st.data) = gf m0 (envO.getD i 0) := ge i hi
    dsimp only at this
    rwa [e] at this

end

end

#guard_axioms serial_run

end ProverAsm.Bus.X64.Products.Vert
