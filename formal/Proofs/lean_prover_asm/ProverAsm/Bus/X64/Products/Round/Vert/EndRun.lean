module

public import ProverAsm.Bus.X64.Products.Round.Vert.EnvRun
public import ProverAsm.Bus.X64.Products.Round.Vert.EndCuts
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Heavy

/-!
# The vertical fold: its end

`drops_run`: from 8350 to 8374: the coarsened runs and the list of the tasks are freed. `tree_end`: for the tree `t`, its new groups take the place of the old ones, its scalars and its old runs are freed, its rows are halved and its
runs coarsened. `end_run`: both, to 8474.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build ProverAsm.Contract.Bus.Balance
open ProverAsm.Bus.X64.Coarsen (CoarsenAbort)

set_option Elab.async false

@[expose] public section

/-- **The thirteen words of a tree's state**: the scalars' `Vec`, the groups', the spare groups', the runs', the rows. -/
structure TreeW (m0 m : MachineData) (t : Nat) (v gr sp o : Buf) (vl gl sl ol rows : Nat) : Prop where
  values : VecW m0 m (trO t) v vl
  groups : VecW m0 m (trO t + 24) gr gl
  spare : VecW m0 m (trO t + 48) sp sl
  ones : VecW m0 m (trO t + 72) o ol
  rows : FW m0 m (trO t + 96) rows

end

public section

theorem TreeW.keep {m0 m m' : MachineData} {t : Nat} {v gr sp o : Buf} {vl gl sl ol rows : Nat} (h : TreeW m0 m t v gr sp o vl gl sl ol rows) (ht : t < 3) {L : List (Nat × Nat)} (hf : FrSame m0 L m.dmem m'.dmem) (hc : clear L (trO t) 104 = true) :
    TreeW m0 m' t v gr sp o vl gl sl ol rows := by
  have sub : ∀ o, o + 8 ≤ 104 → clear L (trO t + o) = true := fun o h2 ↦ by
    refine List.all_eq_true.mpr fun r hr ↦ ?_
    have := List.all_eq_true.mp hc r hr
    simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢
    omega
  have w : ∀ o {v}, o + 8 ≤ 104 → FW m0 m (trO t + o) v → FW m0 m' (trO t + o) v := fun o {v} ho h ↦ hf.word (sub o ho) (by unfold trO; omega) h
  have vw : ∀ o {b n}, o + 24 ≤ 104 → VecW m0 m (trO t + o) b n → VecW m0 m' (trO t + o) b n := fun o {b n} ho ⟨h1, h2, h3⟩ ↦ ⟨w o (by omega) h1, w (o + 8) (by omega) h2, w (o + 16) (by omega) h3⟩
  exact ⟨vw 0 (by decide) h.values, vw 24 (by decide) h.groups, vw 48 (by decide) h.spare, vw 72 (by decide) h.ones, w 96 (by decide) h.rows⟩

theorem nil_nat [Kraken.Labels] {env : Env} {e : Sym} {n : Nat} {b : Bool} (h : e.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (hb : (nilC e).eval env = b) : b = decide (n = 0) := by
  have hb : CmpOp.eq.apply .W64 (e.eval env) (BitVec.ofNat 64 0) = b := hb
  rw [h] at hb
  exact cmp_eq hn (by decide) hb

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {own hold rest : List (BitVec 64 × Nat)} {d0 : DataMem}

local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
local notation "Hold'" => Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines

/-- **A `Vec` of the frame is freed**, if it has a block. -/
theorem free_vec (H : Home') (hp : Placed productsCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) {i o n z : Nat} (hok : walkOk productsCode jumpTargets [n] (vecFree i o n) (wFree n) = true ∧ staysB wrV (wFree n) = true) {b : Buf}
    (P : Hold' (depth m0) (b.block z ++ own) σ' st.data) (hh : ∀ x ∈ hold, x ∈ own) (hb : b.cap < 2 ^ 64) (w1 : FW m0 st.data o b.cap) (w2 : FW m0 st.data (o + 8) b.ptr.toNat) (hpc : st.pc = Host.addrOf (k + i)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + n) → Hold' (depth m0) own σ'' st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hsym : "free" ∈ runtimeSyms := by decide
  let vs : List (BitVec 64) := [gotAddr "free", 0, BitVec.ofNat 64 b.cap, b.ptr]
  have hrs : (vecFree i o n).regions (ghosts m0 vs) = frameReg m0 :: [(gotAddr "free", 8)] := rfl
  have b1 : ((vecFree i o n).envAt k (ghosts m0 vs) st.data).base 1 = gotAddr "free" := base_at (i := 0) hrs rfl
  refine P.walk H hp hok (bs := []) (bd := []) (fs := [(o, .var 20), (o + 8, .var 21)]) (ms := [⟨1, 0, 8, .label "free"⟩]) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P.kept hsym) (List.pairwise_singleton _ _) hpc trivial
    ⟨by show FW m0 _ _ (BitVec.ofNat 64 b.cap).toNat; rw [nat64 hb]; exact w1, w2, trivial⟩ (fun w hw ↦ ?_) ⟨b1, trivial⟩ trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw x hx ↦ ?_) hs
    ⟨fun st1 G s1 hlv ↦ ?_, fun st1 G s1 hlv ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hw, b1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label P.kept hsym
  · simp only [wFree, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hx
  all_goals
    obtain ⟨P1, m1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, -⟩ := G.live rfl
    have hc := nil_nat (n := b.cap) rfl hb G.conds.1
    have o1 : OwnSame (b.block z ++ own) st.data.dmem st1.data.dmem := walk_same H P.kept (fun _ ↦ fun h ↦ absurd rfl h) m1
    have o2 := o1.sub fun x (hx : x ∈ own) ↦ List.mem_append_right _ hx
  · have e : b.block z = [] := by rw [Buf.block, ite_eq_left (of_decide_eq_true hc.symm)]
    rw [e] at P1
    exact cont st1 σ' (G.stop _ rfl) P1 f1 o2 s1
  · have e : b.block z = [(b.ptr, z * b.cap)] := by rw [Buf.block, ite_eq_right (of_decide_eq_false hc.symm)]
    rw [e] at P1
    have hnd := List.nodup_cons.mp (own_nodup P1.kept)
    obtain ⟨g1, g2⟩ := G.stop _ rfl
    exact P1.free H hfree hSr (fun hx ↦ hnd.1 (hh _ hx)) g1 r1.2.1 s1 fun st2 σ2 P2 A ↦ cont st2 σ2 (A.pc.trans g2) P2 (f1.into A.frame (by unfold within; rfl)) (o2.trans A.blocks) A.reach

set_option maxHeartbeats 2000000 in
/-- **The end of the tree `t`.** Its scalars `v` and its old runs `o` are freed; its groups `gr` and its spare ones `sp` change places; the runs are coarsened into `c`. -/
theorem tree_end (H : Home') (hp : Placed productsCode k) (hfree : FreeSpec rt Sr) (hspec : CoarsenAbort rt Sr) (hSr : Sr + 3184 ≤ S) {t : Nat} (ht : t < 3) {v gr sp o : Buf} {vl gl sl rows : Nat} {ones : List (Nat × Nat)}
    (P : Hold' (depth m0) (v.block 24 ++ (o.block 16 ++ rest)) σ' st.data) (hh : ∀ x ∈ hold, x ∈ rest) (hv : v.cap < 2 ^ 64) (hg : gr.cap < 2 ^ 64 ∧ gl < 2 ^ 64) (hsp : sp.cap < 2 ^ 64 ∧ sl < 2 ^ 64) (ho : ones.length ≤ o.cap ∧ ones.length + 1 < 2 ^ 52 ∧ o.cap < 2 ^ 64)
    (hrw : rows < 2 ^ 64) (hr : RangesAt st.data.dmem o.ptr ones) (w : TreeW m0 st.data t v gr sp o vl gl sl ones.length rows) (hpc : st.pc = Host.addrOf (k + swapI t)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ'' (c : Buf), st'.pc = Host.addrOf (k + swapI (t + 1)) → Hold' (depth m0) (c.block 16 ++ rest) σ'' st'.data → TreeW m0 st'.data t ⟨8, 0⟩ sp gr c 0 sl gl (ProverAsm.Model.Gkr.coarsen ones 1).length (rows / 2) →
      VecOk' c (ProverAsm.Model.Gkr.coarsen ones 1).length → RangesAt st'.data.dmem c.ptr (ProverAsm.Model.Gkr.coarsen ones 1) → FrSame m0 [(trO t, trO t + 104), (672, 696)] st.data.dmem st'.data.dmem → OwnSame rest st.data.dmem st'.data.dmem →
      Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hin : ∀ t < 3, within [(trO t + 24, trO t + 72)] [(trO t, trO t + 104), (672, 696)] = true ∧ within [(trO t, trO t + 24), (trO t + 96, trO t + 104)] [(trO t, trO t + 104), (672, 696)] = true ∧
      within [(672, 696)] [(trO t, trO t + 104), (672, 696)] = true ∧ within [(trO t + 72, trO t + 96)] [(trO t, trO t + 104), (672, 696)] = true := by decide
  obtain ⟨i1, i2, i3, i4⟩ := hin t ht
  -- The runs are coarsened, and the rest.
  have mid : ∀ (st2 : MachineState) (σ2 : RtState), st2.pc = Host.addrOf (k + emptyI t) → Hold' (depth m0) (o.block 16 ++ rest) σ2 st2.data → TreeW m0 st2.data t v sp gr o vl sl gl ones.length rows → RangesAt st2.data.dmem o.ptr ones →
      FrSame m0 [(trO t, trO t + 104), (672, 696)] st.data.dmem st2.data.dmem → OwnSame rest st.data.dmem st2.data.dmem → Reaches s0 st2 → Eventually (step1 Host.exe) Q st2 := fun st2 σ2 pc2 P2 w2 r2 f2 o2 s2 ↦ by
    let vs : List (BitVec 64) := [0, 0, o.ptr, BitVec.ofNat 64 ones.length, BitVec.ofNat 64 rows]
    have hrs : (empty t).regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
    refine P2.walk H hp (empty_ok t ht) (bs := []) (bd := []) (fs := [(trO t + 80, .var 20), (trO t + 88, .var 21), (trO t + 96, .var 22)]) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil pc2 trivial
      ⟨w2.ones.2.1, by show FW m0 _ _ (BitVec.ofNat 64 _).toNat; rw [nat64 (by omega)]; exact w2.ones.2.2, by show FW m0 _ _ (BitVec.ofNat 64 _).toNat; rw [nat64 hrw]; exact w2.rows, trivial⟩ (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (c := (0, 0)) (.inl rfl) (fun w hw x hx ↦ by rw [List.mem_singleton.mp hw] at hx; cases hx) s2 ⟨fun st3 G s3 hlv ↦ ?_, trivial⟩
    obtain ⟨P3, m3⟩ := hlv rfl
    obtain ⟨-, f3, -, r3, w3, -⟩ := G.live rfl
    replace f3 : FrSame m0 [(trO t, trO t + 24), (trO t + 96, trO t + 104)] st2.data.dmem st3.data.dmem := f3
    obtain ⟨-, a1, a2, a3, -⟩ := r3
    obtain ⟨x1, x2, x3, x4, -⟩ := w3
    have o3 : OwnSame (o.block 16 ++ rest) st2.data.dmem st3.data.dmem := walk_same H P2.kept (fun _ ↦ fun h ↦ absurd rfl h) m3
    have r3' := runs_keep o3 (c := o) (fun _ ↦ List.mem_append_left _) ho.1 r2
    obtain ⟨g1, g2⟩ := G.stop _ rfl
    refine P3.coarsen H hspec hSr g1 (o := 672) (a1.trans (frame_ptr H hrs 672)) (by decide) (by rw [a3]; exact nat64 (by omega)) (by rw [a2]; exact r3') ho.2.1 (fun h0 ↦ ?_) (by decide) s3 stop fun st4 σ4 c pc4 P4 f4 _ o4 c4 r4 s4 ↦ ?_
    · refine ⟨(o.ptr, 16 * o.cap), List.mem_append_left _ (by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_singleton_self _), a2.symm, by simp only; omega⟩
    obtain ⟨v4, k4⟩ := vec_words c4
    have cl : ∀ t < 3, clear [(672, 696)] (trO t) 104 = true ∧ clear [(672, 696)] (trO t + 8) = true ∧ clear [(672, 696)] (trO t + 16) = true ∧ clear [(672, 696)] (trO t) = true ∧ clear [(672, 696)] (trO t + 96) = true ∧
        (clear [(trO t, trO t + 24), (trO t + 96, trO t + 104)] (trO t + 24) && clear [(trO t, trO t + 24), (trO t + 96, trO t + 104)] (trO t + 24 + 8) && clear [(trO t, trO t + 24), (trO t + 96, trO t + 104)] (trO t + 24 + 16)) = true ∧
        (clear [(trO t, trO t + 24), (trO t + 96, trO t + 104)] (trO t + 48) && clear [(trO t, trO t + 24), (trO t + 96, trO t + 104)] (trO t + 48 + 8) && clear [(trO t, trO t + 24), (trO t + 96, trO t + 104)] (trO t + 48 + 16)) = true ∧
        (clear [(trO t, trO t + 24), (trO t + 96, trO t + 104)] (trO t + 72) && clear [(trO t, trO t + 24), (trO t + 96, trO t + 104)] (trO t + 72 + 8) && clear [(trO t, trO t + 24), (trO t + 96, trO t + 104)] (trO t + 72 + 16)) = true := by decide
    obtain ⟨z1, -, -, -, -, z6, z7, z8⟩ := cl t ht
    have bt : trO t + 104 ≤ 2120 := by unfold trO; omega
    have hrows : (Sym.bin .shr .W64 (.var 22) (.lit 1)).eval ((empty t).envAt k (ghosts m0 vs) st2.data) = BitVec.ofNat 64 (rows / 2) := by
      show BinOp.apply .shr .W64 (BitVec.ofNat 64 rows) (BitVec.ofNat 64 1) = _
      rw [Round.shr_apply _ (by decide)]
      refine Round.ofNat_of_toNat ?_
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    have w3' : TreeW m0 st3.data t ⟨8, 0⟩ sp gr o 0 sl gl ones.length (rows / 2) := ⟨⟨x1, x2, x3⟩, w2.groups.keep f3 z6 (by omega), w2.spare.keep f3 z7 (by omega), w2.ones.keep f3 z8 (by omega), by
      have h := x4
      dsimp only at h
      rwa [hrows, nat64 (by omega)] at h⟩
    have w4 := w3'.keep ht f4 z1
    have q4 := (o3.trans o4)
    -- The old runs are freed.
    have pm : (o.block 16 ++ (c.block 16 ++ rest)).Perm (c.block 16 ++ (o.block 16 ++ rest)) := by
      rw [List.perm_iff_count]; intro a; simp only [List.count_append]; omega
    refine free_vec H hp hfree hSr (z := 16) (back_ok t ht) (P4.perm pm) (fun x hx ↦ List.mem_append_right _ (hh x hx)) ho.2.2 w4.ones.1 w4.ones.2.1 (pc4.trans g2) s4 fun st5 σ5 pc5 P5 f5 o5 s5 ↦ ?_
    have w5 := w4.keep ht f5 rfl
    have v5 := v4.keep f5 rfl (by decide)
    have r5 := runs_keep o5 (c := c) (fun _ ↦ List.mem_append_left _) k4.1 r4
    -- The new runs are the tree's.
    let vs2 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 c.cap, c.ptr, BitVec.ofNat 64 (ProverAsm.Model.Gkr.coarsen ones 1).length]
    have hrs2 : (runs t).regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
    have b5 := (VecW.bv k4).mp v5
    refine P5.walk H hp (runs_ok t ht) (bs := []) (bd := []) (fs := [(672, .var 20), (680, .var 21), (688, .var 22)]) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs2 (fun _ h ↦ by cases h) .nil pc5 trivial ⟨b5.1, b5.2.1, b5.2.2, trivial⟩ (fun _ h ↦ by cases h) trivial trivial
      (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw x hx ↦ by rw [List.mem_singleton.mp hw] at hx; cases hx) s5 ⟨fun st6 G6 s6 hlv6 ↦ ?_, trivial⟩
    obtain ⟨P6, m6⟩ := hlv6 rfl
    obtain ⟨-, f6, -, -, w6, -⟩ := G6.live rfl
    replace f6 : FrSame m0 [(trO t + 72, trO t + 96)] st5.data.dmem st6.data.dmem := f6
    obtain ⟨y1, y2, y3, -⟩ := w6
    have o6 : OwnSame (c.block 16 ++ rest) st5.data.dmem st6.data.dmem := walk_same H P5.kept (fun _ ↦ fun h ↦ absurd rfl h) m6
    have cl2 : ∀ t < 3, (clear [(trO t + 72, trO t + 96)] (trO t) && clear [(trO t + 72, trO t + 96)] (trO t + 8) && clear [(trO t + 72, trO t + 96)] (trO t + 16)) = true ∧
        (clear [(trO t + 72, trO t + 96)] (trO t + 24) && clear [(trO t + 72, trO t + 96)] (trO t + 24 + 8) && clear [(trO t + 72, trO t + 96)] (trO t + 24 + 16)) = true ∧
        (clear [(trO t + 72, trO t + 96)] (trO t + 48) && clear [(trO t + 72, trO t + 96)] (trO t + 48 + 8) && clear [(trO t + 72, trO t + 96)] (trO t + 48 + 16)) = true ∧ clear [(trO t + 72, trO t + 96)] (trO t + 96) = true := by decide
    obtain ⟨e1, e2, e3, e4⟩ := cl2 t ht
    have up : ∀ x ∈ rest, x ∈ c.block 16 ++ rest := fun _ ↦ List.mem_append_right _
    refine cont st6 σ5 c (G6.stop _ rfl) P6 ⟨w5.values.keep f6 e1 (by omega), w5.groups.keep f6 e2 (by omega), w5.spare.keep f6 e3 (by omega), (VecW.bv k4).mpr ⟨y1, y2, y3⟩, f6.word e4 (by omega) w5.rows⟩ k4
      (runs_keep o6 (c := c) (fun _ ↦ List.mem_append_left _) k4.1 r5) ((((f2.into f3 i2).into f4 i3).into f5 (by unfold within; rfl)).into f6 i4) ((((o2.trans (q4.sub fun x hx ↦ List.mem_append_right _ hx))).trans (o5.sub up)).trans (o6.sub up)) s6
  -- The groups change places.
  have hsym : "free" ∈ runtimeSyms := by decide
  let vs : List (BitVec 64) := [gotAddr "free", 0, BitVec.ofNat 64 v.cap, v.ptr, BitVec.ofNat 64 gr.cap, gr.ptr, BitVec.ofNat 64 gl, BitVec.ofNat 64 sp.cap, sp.ptr, BitVec.ofNat 64 sl]
  have hrs : (swap t).regions (ghosts m0 vs) = frameReg m0 :: [(gotAddr "free", 8)] := rfl
  have b1 : ((swap t).envAt k (ghosts m0 vs) st.data).base 1 = gotAddr "free" := base_at (i := 0) hrs rfl
  have bw : ∀ {o' x : Nat}, x < 2 ^ 64 → FW m0 st.data o' x → FW m0 st.data o' (BitVec.ofNat 64 x).toNat := fun hx h ↦ by rw [nat64 hx]; exact h
  refine P.walk H hp (swap_ok t ht) (bs := []) (bd := []) (fs := [(trO t, .var 20), (trO t + 8, .var 21), (trO t + 24, .var 22), (trO t + 32, .var 23), (trO t + 40, .var 24), (trO t + 48, .var 25), (trO t + 56, .var 26), (trO t + 64, .var 27)])
    (ms := [⟨1, 0, 8, .label "free"⟩]) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P.kept hsym) (List.pairwise_singleton _ _) hpc trivial
    ⟨bw hv w.values.1, w.values.2.1, bw hg.1 w.groups.1, w.groups.2.1, bw hg.2 w.groups.2.2, bw hsp.1 w.spare.1, w.spare.2.1, bw hsp.2 w.spare.2.2, trivial⟩ (fun w hw ↦ ?_) ⟨b1, trivial⟩ trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl)
    (fun w hw x hx ↦ ?_) hs ⟨fun st1 G s1 hlv ↦ ?_, fun st1 G s1 hlv ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hw, b1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label P.kept hsym
  · simp only [wSwap, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hx
  all_goals
    obtain ⟨P1, m1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
    replace f1 : FrSame m0 [(trO t + 24, trO t + 72)] st.data.dmem st1.data.dmem := f1
    have hc := nil_nat (n := v.cap) rfl hv G.conds.1
    have o1 : OwnSame (v.block 24 ++ (o.block 16 ++ rest)) st.data.dmem st1.data.dmem := walk_same H P.kept (fun _ ↦ fun h ↦ absurd rfl h) m1
    have o1' := o1.sub fun x (hx : x ∈ o.block 16 ++ rest) ↦ List.mem_append_right _ hx
    have cl : ∀ t < 3, (clear [(trO t + 24, trO t + 72)] (trO t) && clear [(trO t + 24, trO t + 72)] (trO t + 8) && clear [(trO t + 24, trO t + 72)] (trO t + 16)) = true ∧
        (clear [(trO t + 24, trO t + 72)] (trO t + 72) && clear [(trO t + 24, trO t + 72)] (trO t + 72 + 8) && clear [(trO t + 24, trO t + 72)] (trO t + 72 + 16)) = true ∧ clear [(trO t + 24, trO t + 72)] (trO t + 96) = true := by decide
    obtain ⟨z1, z2, z3⟩ := cl t ht
    have bt : trO t + 104 ≤ 2120 := by unfold trO; omega
    obtain ⟨y1, y2, y3, y4, y5, y6, -⟩ := w1
    have vb : ∀ {o' x : Nat}, x < 2 ^ 64 → FW m0 st1.data o' (BitVec.ofNat 64 x).toNat → FW m0 st1.data o' x := fun hx h ↦ by rwa [nat64 hx] at h
    have w1' : TreeW m0 st1.data t v sp gr o vl sl gl ones.length rows := ⟨w.values.keep f1 z1 (by omega), ⟨vb hsp.1 y1, y2, vb hsp.2 y3⟩, ⟨vb hg.1 y4, y5, vb hg.2 y6⟩, w.ones.keep f1 z2 (by omega), f1.word z3 (by omega) w.rows⟩
    have r1' := runs_keep o1' (c := o) (fun _ ↦ List.mem_append_left _) ho.1 hr
    have f1' := FrSame.into (L1 := [(trO t + 24, trO t + 72)]) (fun _ _ _ ↦ rfl) f1 i1
  · have e : v.block 24 = [] := by rw [Buf.block, ite_eq_left (of_decide_eq_true hc.symm)]
    rw [e] at P1
    exact mid st1 σ' (G.stop _ rfl) P1 w1' r1' f1' (o1'.sub fun x hx ↦ List.mem_append_right _ hx) s1
  · have e : v.block 24 = [(v.ptr, 24 * v.cap)] := by rw [Buf.block, ite_eq_right (of_decide_eq_false hc.symm)]
    rw [e] at P1
    have hnd := List.nodup_cons.mp (own_nodup P1.kept)
    obtain ⟨g1, g2⟩ := G.stop _ rfl
    refine P1.free H hfree hSr (fun hx ↦ hnd.1 (show _ ∈ o.block 16 ++ rest from List.mem_append_right _ (hh _ hx))) g1 r1.2.1 s1 fun st2 σ2 P2 A ↦ ?_
    exact mid st2 σ2 (A.pc.trans g2) P2 (w1'.keep ht A.frame rfl) (runs_keep A.blocks (c := o) (fun _ ↦ List.mem_append_left _) ho.1 r1') (f1'.into A.frame (by unfold within; rfl)) ((o1'.trans A.blocks).sub fun x hx ↦ List.mem_append_right _ hx) A.reach

/-- **What the end of a tree asks of its state**, besides its blocks. -/
structure EndIn (m0 m : MachineData) (v gr sp o : Nat → Buf) (vl gl sl rows : Nat → Nat) (ones : Nat → List (Nat × Nat)) (t : Nat) : Prop where
  words : TreeW m0 m t (v t) (gr t) (sp t) (o t) (vl t) (gl t) (sl t) (ones t).length (rows t)
  runs : RangesAt m.dmem (o t).ptr (ones t)
  v : (v t).cap < 2 ^ 64
  gr : (gr t).cap < 2 ^ 64 ∧ gl t < 2 ^ 64
  sp : (sp t).cap < 2 ^ 64 ∧ sl t < 2 ^ 64
  o : (ones t).length ≤ (o t).cap ∧ (ones t).length + 1 < 2 ^ 52 ∧ (o t).cap < 2 ^ 64
  rows : rows t < 2 ^ 64

/-- **What it gives.** -/
structure EndOut (m0 m : MachineData) (gr sp c : Nat → Buf) (gl sl rows : Nat → Nat) (ones : Nat → List (Nat × Nat)) (t : Nat) : Prop where
  words : TreeW m0 m t ⟨8, 0⟩ (sp t) (gr t) (c t) 0 (sl t) (gl t) (ProverAsm.Model.Gkr.coarsen (ones t) 1).length (rows t / 2)
  ok : VecOk' (c t) (ProverAsm.Model.Gkr.coarsen (ones t) 1).length
  runs : RangesAt m.dmem (c t).ptr (ProverAsm.Model.Gkr.coarsen (ones t) 1)

omit [Host] in
theorem EndIn.keep {m m' : MachineData} {v gr sp o : Nat → Buf} {vl gl sl rows : Nat → Nat} {ones : Nat → List (Nat × Nat)} {t : Nat} (h : EndIn m0 m v gr sp o vl gl sl rows ones t) (ht : t < 3) {L : List (Nat × Nat)} (hf : FrSame m0 L m.dmem m'.dmem)
    (hc : clear L (trO t) 104 = true) (ho : OwnSame own m.dmem m'.dmem) (hb : ∀ x ∈ (o t).block 16, x ∈ own) : EndIn m0 m' v gr sp o vl gl sl rows ones t :=
  { h with words := h.words.keep ht hf hc, runs := runs_keep ho (c := o t) hb h.o.1 h.runs }

omit [Host] in
theorem EndOut.keep {m m' : MachineData} {gr sp c : Nat → Buf} {gl sl rows : Nat → Nat} {ones : Nat → List (Nat × Nat)} {t : Nat} (h : EndOut m0 m gr sp c gl sl rows ones t) (ht : t < 3) {L : List (Nat × Nat)} (hf : FrSame m0 L m.dmem m'.dmem)
    (hc : clear L (trO t) 104 = true) (ho : OwnSame own m.dmem m'.dmem) (hb : ∀ x ∈ (c t).block 16, x ∈ own) : EndOut m0 m' gr sp c gl sl rows ones t :=
  ⟨h.words.keep ht hf hc, h.ok, runs_keep ho (c := c t) hb h.ok.1 h.runs⟩

set_option maxHeartbeats 2000000 in
/-- **The end of the vertical fold** (8350 to 8474). `cs` and `tv` are the `Vec`s of the coarsened runs and of the tasks. -/
theorem end_run (H : Home') (hp : Placed productsCode k) (hfree : FreeSpec rt Sr) (hspec : CoarsenAbort rt Sr) (hSr : Sr + 3184 ≤ S) {v gr sp o cs : Nat → Buf} {tv : Buf} {vl gl sl rows : Nat → Nat} {ones : Nat → List (Nat × Nat)}
    (P : Hold' (depth m0) ((cs 0).block 16 ++ ((cs 1).block 16 ++ ((cs 2).block 16 ++ (tv.block 16 ++ ((v 0).block 24 ++ ((o 0).block 16 ++ ((v 1).block 24 ++ ((o 1).block 16 ++ ((v 2).block 24 ++ ((o 2).block 16 ++ rest)))))))))) σ' st.data)
    (hh : ∀ x ∈ hold, x ∈ rest) (hcs : ∀ t < 3, (cs t).cap < 2 ^ 64 ∧ FW m0 st.data (992 + 24 * t) (cs t).cap ∧ FW m0 st.data (992 + 24 * t + 8) (cs t).ptr.toNat) (htv : tv.cap < 2 ^ 64 ∧ FW m0 st.data 648 tv.cap ∧ FW m0 st.data 656 tv.ptr.toNat)
    (I : ∀ t < 3, EndIn m0 st.data v gr sp o vl gl sl rows ones t) (hpc : st.pc = Host.addrOf (k + 8350)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ'' (c : Nat → Buf), st'.pc = Host.addrOf (k + 8474) → Hold' (depth m0) ((c 2).block 16 ++ ((c 1).block 16 ++ ((c 0).block 16 ++ rest))) σ'' st'.data → (∀ t < 3, EndOut m0 st'.data gr sp c gl sl rows ones t) →
      FrSame m0 [(672, 696), (1808, 2120)] st.data.dmem st'.data.dmem → OwnSame rest st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have dk : ∀ {o' x : Nat} {m m' : MachineData}, o' + 8 ≤ 3072 → FrSame m0 [] m.dmem m'.dmem → FW m0 m o' x → FW m0 m' o' x := fun h hf hw ↦ hf.word rfl h hw
  have c0 := hcs 0 (by decide)
  have c1 := hcs 1 (by decide)
  have c2 := hcs 2 (by decide)
  -- The blocks that are freed first.
  refine free_vec H hp hfree hSr (z := 16) (drop_ok (8350, 992) (by simp [drops])) P (fun x hx ↦ by simp only [List.mem_append]; simp [hh x hx]) c0.1 c0.2.1 c0.2.2 hpc hs fun st1 σ1 p1 P1 f1 o1 s1 ↦ ?_
  refine free_vec H hp hfree hSr (z := 16) (drop_ok (8356, 1016) (by simp [drops])) P1 (fun x hx ↦ by simp only [List.mem_append]; simp [hh x hx]) c1.1 (dk (by decide) f1 c1.2.1) (dk (by decide) f1 c1.2.2) p1 s1 fun st2 σ2 p2 P2 f2 o2 s2 ↦ ?_
  have f12 : FrSame m0 [] st.data.dmem st2.data.dmem := f1.into f2 (by decide)
  refine free_vec H hp hfree hSr (z := 16) (drop_ok (8362, 1040) (by simp [drops])) P2 (fun x hx ↦ by simp only [List.mem_append]; simp [hh x hx]) c2.1 (dk (by decide) f12 c2.2.1) (dk (by decide) f12 c2.2.2) p2 s2 fun st3 σ3 p3 P3 f3 o3 s3 ↦ ?_
  have f13 : FrSame m0 [] st.data.dmem st3.data.dmem := f12.into f3 (by decide)
  refine free_vec H hp hfree hSr (z := 16) (drop_ok (8368, 648) (by simp [drops])) P3 (fun x hx ↦ by simp only [List.mem_append]; simp [hh x hx]) htv.1 (dk (by decide) f13 htv.2.1) (dk (by decide) f13 htv.2.2) p3 s3 fun st4 σ4 p4 P4 f4 o4 s4 ↦ ?_
  have f14 : FrSame m0 [] st.data.dmem st4.data.dmem := f13.into f4 (by decide)
  have r : ∀ {x : BitVec 64 × Nat} (a : List (BitVec 64 × Nat)) {b : List (BitVec 64 × Nat)}, x ∈ b → x ∈ a ++ b := fun a _ h ↦ List.mem_append_right a h
  have o14 := ((((o1.sub fun x hx ↦ r _ (r _ (r _ hx))).trans (o2.sub fun x hx ↦ r _ (r _ hx))).trans (o3.sub fun x hx ↦ r _ hx)).trans o4)
  have I4 : ∀ t < 3, EndIn m0 st4.data v gr sp o vl gl sl rows ones t := fun t ht ↦ (I t ht).keep ht f14 rfl o14 fun x hx ↦ by
    match t, ht with
    | 0, _ => exact r _ (List.mem_append_left _ hx)
    | 1, _ => exact r _ (r _ (r _ (List.mem_append_left _ hx)))
    | 2, _ => exact r _ (r _ (r _ (r _ (r _ (List.mem_append_left _ hx)))))
  -- The three trees.
  have E0 := I4 0 (by decide)
  refine tree_end H hp hfree hspec hSr (t := 0) (by decide) P4 (fun x hx ↦ r _ (r _ (r _ (r _ (hh x hx))))) E0.v E0.gr E0.sp E0.o E0.rows E0.runs E0.words p4 s4 stop fun st5 σ5 d0' p5 P5 w5 k5 r5 f5 o5 s5 ↦ ?_
  have E1 := (I4 1 (by decide)).keep (by decide) f5 (by decide) o5 fun x hx ↦ r _ (List.mem_append_left _ hx)
  have E2 := (I4 2 (by decide)).keep (by decide) f5 (by decide) o5 fun x hx ↦ r _ (r _ (r _ (List.mem_append_left _ hx)))
  have q5 : ((v 1).block 24 ++ ((o 1).block 16 ++ (d0'.block 16 ++ ((v 2).block 24 ++ ((o 2).block 16 ++ rest))))).Perm (d0'.block 16 ++ ((v 1).block 24 ++ ((o 1).block 16 ++ ((v 2).block 24 ++ ((o 2).block 16 ++ rest))))) := by
    rw [List.perm_iff_count]; intro a; simp only [List.count_append]; omega
  refine tree_end H hp hfree hspec hSr (t := 1) (by decide) (P5.perm q5) (fun x hx ↦ r _ (r _ (r _ (hh x hx)))) E1.v E1.gr E1.sp E1.o E1.rows E1.runs E1.words p5 s5 stop fun st6 σ6 d1' p6 P6 w6 k6 r6 f6 o6 s6 ↦ ?_
  have E2' := E2.keep (by decide) f6 (by decide) o6 fun x hx ↦ r _ (r _ (List.mem_append_left _ hx))
  have q6 : ((v 2).block 24 ++ ((o 2).block 16 ++ (d1'.block 16 ++ (d0'.block 16 ++ rest)))).Perm (d1'.block 16 ++ (d0'.block 16 ++ ((v 2).block 24 ++ ((o 2).block 16 ++ rest)))) := by
    rw [List.perm_iff_count]; intro a; simp only [List.count_append]; omega
  refine tree_end H hp hfree hspec hSr (t := 2) (by decide) (P6.perm q6) (fun x hx ↦ r _ (r _ (hh x hx))) E2'.v E2'.gr E2'.sp E2'.o E2'.rows E2'.runs E2'.words p6 s6 stop fun st7 σ7 d2' p7 P7 w7 k7 r7 f7 o7 s7 ↦ ?_
  let c : Nat → Buf := fun u ↦ if u = 0 then d0' else if u = 1 then d1' else d2'
  have R0 : EndOut m0 st7.data gr sp c gl sl rows ones 0 := by
    have a : EndOut m0 st5.data gr sp c gl sl rows ones 0 := ⟨w5, k5, r5⟩
    exact (a.keep (own := d0'.block 16 ++ rest) (by decide) f6 (by decide) (o6.sub fun x hx ↦ (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ r _ (r _ (r _ h))) fun x hx ↦ List.mem_append_left _ hx).keep (own := d1'.block 16 ++ (d0'.block 16 ++ rest)) (by decide) f7 (by decide) o7
      fun x hx ↦ r _ (List.mem_append_left _ hx)
  have R1 : EndOut m0 st7.data gr sp c gl sl rows ones 1 := by
    have a : EndOut m0 st6.data gr sp c gl sl rows ones 1 := ⟨w6, k6, r6⟩
    exact a.keep (by decide) f7 (by decide) o7 fun x hx ↦ List.mem_append_left _ hx
  refine cont st7 σ7 c p7 P7 (fun t ht ↦ ?_) ((((f14.mono (by decide)).into f5 (by decide)).into f6 (by decide)).into f7 (by decide))
    ((((o14.sub fun x hx ↦ r _ (r _ (r _ (r _ (r _ (r _ hx)))))).trans (o5.sub fun x hx ↦ r _ (r _ (r _ (r _ hx))))).trans (o6.sub fun x hx ↦ r _ (r _ (r _ hx)))).trans (o7.sub fun x hx ↦ r _ (r _ hx))) s7
  match t, ht with
  | 0, _ => exact R0
  | 1, _ => exact R1
  | 2, _ => exact ⟨w7, k7, r7⟩

end

#guard_axioms end_run

end ProverAsm.Bus.X64.Products.Vert
