module

public import ProverAsm.Bus.X64.Products.Round.Vert.Env
public import ProverAsm.Bus.X64.Products.Round.Vert.Kit
public import ProverAsm.Bus.X64.Products.Slots.Tramp.Runs
public import ProverAsm.Bus.X64.Products.Slots.Words
import ProverAsm.Bus.X64.Products.Kit.Walk
import ProverAsm.Bus.X64.Products.Two.MsgEnv
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Heavy

/-!
# The vertical fold: a task on the stack of the function

`FoldCx`: the three buffers that the tasks write, apart from all that they read. `fold_call`: a call of the task's closure with its messages at 672.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build
open ProverAsm.Model.Gkr
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The addresses of the folded groups. -/
def dstF (q : Nat → Buf) (t : Fin 3) : BitVec 64 := (q t.val).ptr

/-- The buffer of the tree `t`, as a block. -/
def outB (q : Nat → Buf) (t : Nat) : BitVec 64 × Nat := ((q t).ptr, 1536 * (q t).cap)

/-- The three buffers. -/
def outBs (q : Nat → Buf) : List (BitVec 64 × Nat) := [outB q 0, outB q 1, outB q 2]

/-- **What the fold's tasks write**: each tree's folded groups have room in its buffer; the weights fit them; the inputs are as the code reads them. -/
structure FoldCx (ls : Fin 3 → Layer) (eq : SplitEq) (q : Nat → Buf) : Prop where
  roomy : ∀ t < 3, Roomy (q t) (outN ls t)
  pos : ∀ t < 3, 0 < outN ls t
  fits : ∀ t, EqFits eq (Vertical.nOutOf (inps ls) t) ∧ LoFits eq (Vertical.nOutOf (inps ls) t)
  ok : ∀ t, VInputOk (inps ls t)

/-- The messages of the task `i`, as twelve times three limbs. -/
def flatV (ls : Fin 3 → Layer) (c : E) (eq : SplitEq) (i : Nat) : List E := (List.finRange 3).flatMap fun t ↦ List.ofFn (vfoldValue (inps ls) c eq i t)

/-- The groups that the task `i` writes are written. -/
def Wrote (ls : Fin 3 → Layer) (c : E) (q : Nat → Buf) (d : DataMem) (i : Nat) : Prop :=
  ∀ j ∈ vfoldGroups (inps ls) i, BytesAt d (vfoldOut (dstF q) j).1 (VFold.groupEnc.enc (Vertical.foldGroup (inps ls) (Vertical.splat c) j.1 j.2))

/-- The regions that the task `i` writes. -/
abbrev taskO (ls : Fin 3 → Layer) (q : Nat → Buf) (i : Nat) : List (BitVec 64 × Nat) := (vfoldGroups (inps ls) i).map (vfoldOut (dstF q))

end

public section

theorem flatV_len (ls : Fin 3 → Layer) (c : E) (eq : SplitEq) (i : Nat) : (flatV ls c eq i).length = 12 := by simp [flatV, List.length_flatMap]

/-- **The entry of a closure** with its output at `o` in the frame and others, `ex`, in the held blocks `bs`, which it does not read. -/
theorem outs_pre [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks rw W : List (BitVec 64 × Nat)} {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {own rd bs ex : List (BitVec 64 × Nat)}
    (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines own m) (hSr : Sr + 3184 ≤ S) (Rt : RoAt S σ T pool wp tb cell sc blocks rw m0 (tableRegions productsRodata))
    (hT : TablesAt m0 S productsRodata) {F : List (Nat × Nat)} {o n : Nat} (hn : 0 < n) (ho : o + n ≤ 3072) (hrd : ∀ b ∈ rd, b ∈ own) (hF : ∀ r ∈ F, r.1 + r.2 ≤ 3072 ∧ (r.1 + r.2 ≤ o ∨ o + n ≤ r.1))
    {Pr : DataMem → Prop} (hP : Reads (TaskIn m0 rd F) Pr m.dmem) (hrt : RtPre rt Sr σ' m) (hcr : CallRule m) (hbs : ∀ b ∈ bs, b ∈ own ∧ b ∉ rd) (hex : ∀ r ∈ ex, 0 < r.2 ∧ NoWrap r.1 r.2 ∧ ∃ b ∈ bs, ∀ q, InRange r.1 r.2 q → InRange b.1 b.2 q)
    (hpw : ex.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) : TaskPre Sr (TaskIn m0 rd F) Pr ((gf m0 o, n) :: ex) m ∧ TaskData rt Sr ((gf m0 o, n) :: ex) m := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, -, a9⟩, d1⟩ := task_pre H h hSr Rt hT hn ho hrd hF hP hrt hcr
  have hst := stack_wrap H h.rsp hSr
  have hd := H.depth
  have up : ∀ q, scratchRet m Sr q → scratchRet m0 S q := fun q hq ↦ stk_ret H (h.callee_ret H (by omega) (by omega) hq)
  have i1 : ∀ q, InRange (gf m0 o) n q → scratchRet m0 S q ∧ ¬ scratchRet m Sr q := fun q hq ↦ by
    obtain ⟨i, hi, rfl, -, -⟩ := gf_in hq ho
    exact ⟨gf_slot H hi, gf_ret H h.rsp hSr hi⟩
  have exq : ∀ r ∈ ex, ∀ q, InRange r.1 r.2 q → ∃ b ∈ bs, InRange b.1 b.2 q := fun r hr q hq ↦ let ⟨_, _, b, hb, h1⟩ := hex r hr; ⟨b, hb, h1 q hq⟩
  have sym : ["memcpy", "memset"].Sublist runtimeSyms := by decide +kernel
  refine ⟨⟨a1, a2, a3, ⟨a4.1, fun q hq ⟨r, hr, hq'⟩ ↦ ?_⟩, (hrt.gotAt sym fun x hx ↦ ?_).1, a6, fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, hpw⟩, fun q hq ↦ ⟨(a9 q hq).1, fun ⟨r, hr, hq'⟩ ↦ ?_⟩⟩, hcr, Runtime.DataOk.of_inv hrt.2.1 fun q hq hx ↦ ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact a4.2 q hq ⟨_, List.mem_singleton_self _, hq'⟩
    · obtain ⟨b, hb, hq'⟩ := exq r hr q hq'
      rcases h.own_src (hbs b hb).1 hq' with hx | hx
      · rcases hx with hx | hx | ⟨i, hi, hx⟩
        · exact (Rt.free q hq).1 hx
        · obtain ⟨r', hr', hin⟩ := hq
          exact not_none_of_some (mapped_in (Rt.map r' hr') hin) hx
        · exact (Rt.free q hq).2.1 (inl_reg (line_region hi hx))
      · exact (Rt.free q hq).2.1 (inr_reg (inr_reg hx))
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨gf_wrap H ho, hn, fun l hl i hi hx ↦ H.rt.2.2.2.2.2 l hl i hi (i1 _ hx).1⟩
    · obtain ⟨h0, h1, b, hb, h2⟩ := hex x hx
      refine ⟨h1, h0, fun l hl i hi hx ↦ ?_⟩
      exact h.run.1.2.2.2.1 b (h.own.live b (hbs b hb).1) l hl i hi (h2 _ hx)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact a7 _ (List.mem_singleton_self _)
    · obtain ⟨h0, h1, b, hb, h2⟩ := hex r hr
      exact ⟨fun i hi ↦ (live_byte h.la (h.own.live b (hbs b hb).1) (h2 _ (inRange_lt' hi))).1, h1, Fragment.apart_of_disjoint h0 (by omega) h1 hst fun q h3 h4 ↦ h.own_stk H (hbs b hb).1 (h2 q h3) (up q h4)⟩
  · obtain ⟨h0, h1, b, hb, h2⟩ := hex r hr
    exact Fragment.apart_of_disjoint hn h0 (gf_wrap H ho) h1 fun q h3 h4 ↦ h.own_stk H (hbs b hb).1 (h2 q h4) (i1 q h3).1
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact (a9 q hq).2 ⟨_, List.mem_singleton_self _, hq'⟩
    · obtain ⟨b, hb, hq'⟩ := exq r hr q hq'
      rcases hq with ⟨b', hb', hq⟩ | ⟨r', hr', hq⟩
      · exact (hbs b hb).2 (own_eq h (hbs b hb).1 (hrd b' hb') hq' hq ▸ hb')
      · obtain ⟨i, hi, rfl, -⟩ := gf_in hq (hF r' hr').1
        exact h.own_stk H (hbs b hb).1 hq' (gf_slot H (by have := (hF r' hr').1; omega))
  · rcases hq with hq | ⟨r, hr, hq⟩
    · exact hrt.2.2.2.1 q hq hx
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact h.stk_rt H (i1 q hq).1 (.inl hx)
      · obtain ⟨b, hb, hq⟩ := exq r hr q hq
        exact (live_byte h.la (h.own.live b (hbs b hb).1) hq).2 hx

section
variable {ls : Fin 3 → Layer} {c : E} {eq : SplitEq} {q : Nat → Buf}

theorem FoldCx.le (X : FoldCx ls eq q) (t : Fin 3) : Vertical.nOutOf (inps ls) t ≤ (q t.val).cap ∧ 0 < Vertical.nOutOf (inps ls) t := by
  have e : outN ls t.val = Vertical.nOutOf (inps ls) t := by rw [outN, vNOut, dite_eq_left t.isLt]
  have h1 := (X.roomy t.val t.isLt).1
  have h2 := X.pos t.val t.isLt
  omega

theorem FoldCx.bufs (X : FoldCx ls eq q) : (q 0).block 1536 ++ ((q 1).block 1536 ++ (q 2).block 1536) = outBs q := by
  have h : ∀ t : Fin 3, (q t.val).block 1536 = [outB q t.val] := fun t ↦ by
    have := X.le t
    rw [Buf.block, ite_eq_right (by omega)]
    rfl
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  rw [h0, h1, h2]
  rfl

theorem outB_mem (t : Fin 3) : outB q t.val ∈ outBs q := by fin_cases t <;> simp [outBs]

/-- **The tasks' regions**: in the buffers, and apart. -/
theorem FoldCx.outs [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W own rest : List (BitVec 64 × Nat)} {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {f : Nat}
    (X : FoldCx ls eq q) (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m) (ho : own = outBs q ++ rest) (y : SlotView) (hk : y.k = 12) :
    (∀ t : Fin 3, NoWrap (dstF q t) (1536 * Vertical.nOutOf (inps ls) t)) ∧ (∀ t, (dstF q t).toNat % 32 = 0) ∧
      OutsOk y (vfoldTasks (vNOut (inps ls))).length (vfoldW (inps ls) (dstF q)) (flatV ls c eq)
        (fun i d ↦ (vfoldGroups (inps ls) i).foldl (fun d j ↦ putBytes d (vfoldOut (dstF q) j).1 (VFold.groupEnc.enc (Vertical.foldGroup (inps ls) (Vertical.splat c) j.1 j.2))) d) (taskO ls q) (fun i d ↦ Wrote ls c q d i) ∧
      OutsSplit (vfoldTasks (vNOut (inps ls))).length (taskO ls q) ∧ ∀ p, vfoldW (inps ls) (dstF q) p → ∃ b ∈ outBs q, InRange b.1 b.2 p := by
  have mem : ∀ t : Fin 3, outB q t.val ∈ own := fun t ↦ by rw [ho]; exact List.mem_append_left _ (outB_mem t)
  have inb : ∀ (t : Fin 3) p, InRange (dstF q t) (1536 * Vertical.nOutOf (inps ls) t) p → InRange (outB q t.val).1 (outB q t.val).2 p := fun t p hp ↦ Nat.lt_of_lt_of_le hp (Nat.mul_le_mul_left _ (X.le t).1)
  have hnw : ∀ t : Fin 3, NoWrap (dstF q t) (1536 * Vertical.nOutOf (inps ls) t) := fun t ↦ by
    have h1 := (own_live h (mem t)).2.1
    have h2 := Nat.mul_le_mul_left 1536 (X.le t).1
    unfold NoWrap at h1 ⊢
    simp only [outB] at h1
    unfold dstF
    omega
  have hnd : (outBs q).Nodup := (List.nodup_append.mp (ho ▸ own_nodup h)).1
  have hne : ∀ t t' : Fin 3, t ≠ t' → outB q t.val ≠ outB q t'.val := by
    simp only [outBs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨n1, n2⟩, n3, -⟩ := hnd
    intro t t' hne
    fin_cases t <;> fin_cases t' <;> first | exact absurd rfl hne | exact n1 | exact n2 | exact n3 | exact Ne.symm n1 | exact Ne.symm n2 | exact Ne.symm n3
  refine ⟨hnw, fun t ↦ ?_, Tramp.vfold_outsOk VFold.groupEnc hk hnw, Tramp.vfold_split hnw fun t t' hne' p h1 h2 ↦ hne t t' hne' (own_eq h (mem t) (mem t') (inb t p h1) (inb t' p h2)), fun p ⟨t, ht⟩ ↦ ⟨_, outB_mem t, inb t p ht⟩⟩
  have := (X.roomy t.val t.isLt).2.2.2
  unfold dstF
  omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {own hold rest : List (BitVec 64 × Nat)} {d0 : DataMem} {L : Fin 3 → TreeBufs} {W : EqBufs} {cs : Nat → Buf} {p : BitVec 64} {cT : Nat}

set_option maxHeartbeats 1000000 in
/-- **The task `i` on the stack of the function**: its environment at `o`, its messages at 672. -/
theorem fold_call (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions productsRodata)) (hT : TablesAt m0 S productsRodata)
    (hsp : VFoldSpec VFold.groupEnc rt Sr) (hSr : Sr + 3184 ≤ S) (X : FoldCx ls eq q) (P : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0 + 8) own σ' st.data) (ho : own = outBs q ++ rest)
    (hh : ∀ b ∈ hold, b ∈ rest) (hr : ∀ b ∈ foldB L W cs p cT, b ∈ rest) (F : FoldIn m0 L ls W eq c cs p cT (fun u ↦ (q u).ptr) st.data) {o : Nat} (ho' : o = 2128 ∨ o = 1344) (hw : ∀ i < 7, FW m0 st.data (o + 8 * i) (gf m0 (envO.getD i 0)).toNat)
    {i : Nat} (hi : i < (vfoldTasks (outN ls)).length) (hpc : st.pc = Kraken.label! vFoldLabel) (hdi : reg st.data .rdi = gf m0 672) (hsi : reg st.data .rsi = gf m0 o) (hdx : (reg st.data .rdx).toNat = i) (hs : Reaches s0 st)
    (cont : ∀ st', Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0) own σ' st'.data → After m0 (Kit.written g m0) s0 st vFoldLabel [(672, 960)] rest st' → EsAt st'.data.dmem (gf m0 672) (flatV ls c eq i) →
      Wrote ls c q st'.data.dmem i → (∀ b ∈ own, ∀ x, InRange b.1 b.2 x → ¬ InRegions (taskO ls q i) x → st'.data.dmem.get? x = st.data.dmem.get? x) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨x1, x2, O, -, x4⟩ := X.outs (c := c) P.kept ho ⟨0, 0, 0, 0, 0, 0, 0, 12⟩ rfl
  have hnd := List.nodup_append.mp (ho ▸ own_nodup P.kept)
  have inr : ∀ b ∈ rest, b ∈ own := fun b hb ↦ ho ▸ List.mem_append_right _ hb
  have inl : ∀ b ∈ outBs q, b ∈ own := fun b hb ↦ ho ▸ List.mem_append_left _ hb
  have nir : ∀ b ∈ outBs q, b ∉ rest := fun b hb hx ↦ hnd.2.2 b hb b hx rfl
  have ho3 : o + 56 ≤ 3072 := by omega
  have env := fold_env H (hold := foldB L W cs p cT) (fun _ h ↦ h) ho3 F hw
  have hpre := fun (h1 : RtPre rt Sr σ' st.data) (h2 : CallRule st.data) ↦ outs_pre (F := foldF o) (o := 672) (n := 288) (bs := outBs q) (ex := taskO ls q i) H P.kept hSr Rt hT (by decide) (by decide) (fun b hb ↦ inr b (hr b hb))
    (by rcases ho' with rfl | rfl <;> decide) env h1 h2 (fun b hb ↦ ⟨inl b hb, fun hx ↦ nir b hb (hr b hx)⟩)
    (fun r hr' ↦ by
      have hp := O.pos i hi r hr'
      have hn := O.noWrap i hi r hr'
      have inw : ∀ x, InRange r.1 r.2 x → ∃ b ∈ outBs q, InRange b.1 b.2 x := fun x hx ↦ x4 x (O.inW i hi x ⟨r, hr', hx⟩)
      refine ⟨hp, hn, ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr'
      refine ⟨_, outB_mem j.1, fun x hx ↦ ?_⟩
      have hlt := Tramp.vfoldGroups_lt hj
      have hle := (X.le j.1).1
      have h1 := (own_live P.kept (inl _ (outB_mem j.1))).2.1
      unfold NoWrap at h1
      simp only [outB] at h1 ⊢
      exact inRange_of_off h1 (by show 1536 * j.2 + 1536 ≤ _; omega) hx) (O.apart i hi)
  have hsp' : Spec (Kraken.label! vFoldLabel) (fun m ↦ VFoldPre rt Sr (inps ls) c eq (dstF q) i (TaskIn m0 (foldB L W cs p cT) (foldF o)) m ∧ reg m .rdi = gf m0 672)
      fun m m' ↦ TaskPost Sr ((gf m0 672, 288) :: taskO ls q i) (fun d ↦ EsAt d (gf m0 672) (flatV ls c eq i) ∧ Wrote ls c q d i) m m' := fun m ⟨h, e⟩ ↦ by
    have := hsp (inps ls) c eq (dstF q) i (TaskIn m0 (foldB L W cs p cT) (foldF o)) m h
    beta_reduce at this
    rw [e] at this
    exact this
  refine P.closure H (Q0 := fun _ d ↦ EsAt d (gf m0 672) (flatV ls c eq i) ∧ Wrote ls c q d i) (o := 672) (n := 288) (bs := outBs q) hSr hsp' hpc (fun h1 h2 ↦ ?_) (by decide) (fun x hx ↦ ?_) inl
    (fun b hb hx ↦ nir b hb (hh b hx)) (by decide) hs fun st' e P' A same ↦ ?_
  · have := hpre h1 h2
    rw [← hsi, ← hdi] at this
    exact ⟨⟨this.1, hdx, hi, fun t ↦ ⟨x2 t, (X.fits t).1, X.ok t, (X.fits t).2⟩, this.2⟩, hdi⟩
  · obtain ⟨r, hr', hx⟩ := hx
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact .inl hx
    · exact .inr (x4 x (O.inW i hi x ⟨r, hr', hx⟩))
  refine cont st' P' { A with blocks := A.blocks.sub fun b hb ↦ List.mem_filter.mpr ⟨inr b hb, decide_eq_true fun hx ↦ nir b hx hb⟩ } e.1 e.2 fun b hb x hx hn ↦ same b hb x hx fun ⟨r, hr', hx'⟩ ↦ ?_
  rcases List.mem_cons.mp hr' with rfl | hr'
  · obtain ⟨j, hj, rfl, -⟩ := gf_in (o := 672) (n := 288) hx' (by decide)
    exact P.kept.own_stk H hb hx (gf_slot H (by omega))
  · exact hn ⟨r, hr', hx'⟩

end

end

end

#guard_axioms fold_call

end ProverAsm.Bus.X64.Products.Vert
