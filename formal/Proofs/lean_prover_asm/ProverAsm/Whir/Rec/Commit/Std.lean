module

public import ProverAsm.Whir.Rec.Commit.Part1
public import ProverAsm.Whir.Rec.Commit.Callees
public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Heavy

/-!
# A level's next commitment: the call of `standard`

- `frame_lent`: a range of the frame as an argument of a callee.
- `standard_at`: the twiddles' tables are at a place of the frame, their two blocks are held. `standard_call`: the encode's, at `1504(%rsp)`.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Statement (TablesAt tableRegions)
open ProverAsm.Statement.TranscriptTier (LiveSwap)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

public section

theorem standard_tables : ∀ t ∈ standardTables, t ∈ recTables ++ calleeTables := by heavy_decide

theorem standard_pos : ∀ t ∈ standardTables, 0 < t.2.length := by heavy_decide

theorem standard_callee : standardLabel ∈ recCallees := callee_mem 2499 (by decide +kernel) (by decide +kernel)

/-- The rows' evaluations take fewer bytes than their tables. -/
theorem evals_lt {N : Nat} (h1 : 1 ≤ N) (hN : N ≤ 63) : 8 * (nttEvals N).length < tableBytes * N := by
  have h : ∀ l : List Nat, (l.flatMap (evalRow N)).length ≤ N * l.length := fun l ↦ by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      have : (evalRow N x).length ≤ N := by unfold evalRow; rw [List.length_map, List.length_range]; omega
      omega
  have h2 := h (List.range N)
  rw [List.length_range] at h2
  have h3 : N * N ≤ 63 * N := Nat.mul_le_mul_right _ hN
  show 8 * ((List.range N).flatMap (evalRow N)).length < 6144 * N
  omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {d1 : DataMem} {own1 own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {L : List (Nat × Nat)} {k : Nat} {st s0 : MachineState}

/-- **A range of the frame for a callee.** -/
theorem frame_lent (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 8) ≤ S) {o n : Nat}
    (ho : o + n + 48 ≤ recFrame) : NoWrap (fr m0 o) n ∧ Mapped m.dmem (fr m0 o) n ∧ ∀ q, InRange (fr m0 o) n q → Mine S ps own m0 q ∧ ¬ scratchRet m Sr q := by
  have h1 := H.rsp
  have h2 : (rspOf m).toNat = (rspOf m0).toNat - (recFrame + 8) := by rw [h.rsp, H.sub (by omega)]
  have e : (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := by
    unfold fr
    rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
  have hw : NoWrap (fr m0 o) n := by unfold NoWrap; rw [e]; omega
  have hq : ∀ q, InRange (fr m0 o) n q → (rspOf m0).toNat - recFrame ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 48 := fun q hq ↦ by
    rw [inRange_iff hw, e] at hq
    omega
  have hsub : (rspOf m - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - (recFrame + 8) - Sr := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h2]
  refine ⟨hw, fun i hi ↦ h.stk_map H (H.stkR.mpr ?_), fun q hx ↦ ⟨.inl ⟨H.stk.mpr ?_, fun hp ↦ ?_⟩, fun hr ↦ ?_⟩⟩
  · have := hq _ (inRange_lt' hi)
    omega
  · have := hq q hx
    omega
  · have := hq q hx
    have := (H.pushes (by omega)).mp hp
    omega
  · have := hq q hx
    unfold scratchRet at hr
    rw [inRange_iff (by rw [hsub]; omega), hsub] at hr
    omega

/-- **A call that allocates and frees nothing**, with a range of the frame to write: each of the blocks `bs` is new. -/
theorem Mid.alloc (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines' own L m)
    (hSr : Sr + (recFrame + 8) ≤ S) {σ'' : RtState} {m' : MachineData} {o n : Nat} (ho : o + n + 48 ≤ recFrame) {G : BitVec 64 → Prop} (hG : ∀ q, G q → InRange (fr m0 o) n q) (hp : RtPost rt Sr σ' σ'' G m m') (hng : NoGift σ' σ'' m)
    (hsp : rspOf m' = rspOf m + 8#64) (hdf : m'.df = false) (hkl : KeepsLive σ' σ'') (hnew : ∀ b ∈ σ''.live, b ∉ σ'.live → Fresh Sr σ' σ'' m m' b.1 b.2)
    {bs : List (BitVec 64 × Nat)} (hbs : bs.Nodup) (hb : ∀ b ∈ bs, b ∈ σ''.live ∧ b ∉ σ'.live) : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines' (bs ++ own) (L ++ [(o, o + n)]) m' := by
  classical
  have how := h.kept.own
  refine h.call H hAr (old := []) (new := σ''.live.filter fun b ↦ decide (b ∉ σ'.live)) (Gr := fun _ ↦ False) hSr hp hsp hdf (fun b ↦ ?_) (by simp) (by simp) (fun q hq ↦ .inl ?_) (fun q hq ho' ↦ ?_) (fun _ h ↦ h.elim) (fun b hb' ↦ .inr fun q hq ↦ ?_)
    (fun b hb' ↦ ?_) ?_ fun b hb' ↦ List.mem_append_right _ (h.sub b hb')
  · rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨fun h ↦ (Classical.em (b ∈ σ'.live)).elim (fun h' ↦ .inl ⟨h', List.not_mem_nil⟩) fun h' ↦ .inr ⟨h, h'⟩, fun h ↦ h.elim (fun h ↦ hkl b h.1) (·.1)⟩
  · have hq := hG q hq
    have hlt : (q - fr m0 o).toNat < n := hq
    refine ⟨o + (q - fr m0 o).toNat, by unfold frN; omega, ?_, _, List.mem_singleton.mpr rfl, by simp only; omega, by simp only; omega, by simp only; omega⟩
    unfold slot
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    show q = fr m0 o + _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  · exfalso
    have hq' := hG q hq
    have hf := frame_lent H h.kept hSr ho
    have hm : (m.dmem.get? q).isSome := mapped_in hf.2.1 hq'
    rcases hng q ho' with h1 | h1
    · have hL : Lent S Sr ps own m0 m [(fr m0 o, n)] := fun r hr ↦ by
        obtain rfl := List.mem_singleton.mp hr
        exact ⟨hf.1, hf.2.2⟩
      exact (hL.now H h.kept (by have : 48 ≤ recFrame := by decide
                                 omega) ⟨_, List.mem_singleton.mpr rfl, hq'⟩).1 h1
    · rw [Option.isNone_iff_eq_none] at h1
      rw [h1] at hm
      exact absurd hm (by decide)
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp hb'
    have hfr := (hnew b h1 (of_decide_eq_true h2)).1.2.2 _ hq
    rw [show b.1 + BitVec.ofNat 64 (q - b.1).toNat = q by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at hfr
    exact hfr.1.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) False.elim
  · rcases List.mem_append.mp hb' with h1 | h1
    · exact .inr (List.mem_filter.mpr ⟨(hb b h1).1, decide_eq_true (hb b h1).2⟩)
    · exact .inl ⟨h1, List.not_mem_nil⟩
  · exact List.nodup_append.mpr ⟨hbs, own_nodup how h.kept.la, fun x hx y hy e ↦ (hb x hx).2 (e ▸ how.live y hy)⟩

/-- **A call of `standard`** with its result at `o(%rsp)`. -/
theorem standard_at {o : Nat} (ho : o + 48 + 48 ≤ recFrame) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0)
    (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 8) (R0 : RoAt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 readOnly)
    (hspec : ∀ σ dim, SpecOrAbort (Kraken.label! standardLabel) (StandardPre rt Sr σ dim) (StandardPost rt Sr σ dim)) (hSr : Sr + (recFrame + 8) ≤ S)
    (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 (recFrame + 8) σ' lines' own L st.data) (hpc : st.pc = Kraken.label! standardLabel) (hr : Reaches s0 st)
    (hdi : reg st.data .rdi = fr m0 o) {N : Nat} (hsi : (reg st.data .rsi).toNat = N) (h1 : 1 ≤ N) (hN : N ≤ 63) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' ev tb', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ'' lines' ((ev, 8 * (nttEvals N).length) :: (tb', tableBytes * N) :: own) (L ++ [(o, o + 48)]) st'.data →
      st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → NttAt st'.data.dmem (fr m0 o) ev tb' N → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hk := hM.kept
  have h8 : 8 ≤ recFrame + 8 := by omega
  have hS : 48 ≤ S := by have : 48 ≤ recFrame := by decide
                         omega
  obtain ⟨f1, f2, f3⟩ := frame_lent H hk hSr (o := o) (n := 48) ho
  have R := R0.sub (ts' := tableRegions standardTables) fun r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, standard_tables t ht, rfl⟩))
  obtain ⟨-, -, -, -, ⟨-, -, htab, -⟩, -⟩ := hE.pre
  have hlent : Lent S Sr a.ps own m0 st.data [(reg st.data .rdi, nttBytes)] := fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    rw [hdi]
    exact ⟨f1, f3⟩
  have hpre : StandardPre rt Sr σ' N st.data := by
    refine ⟨hk.df, (hk.rule H (by decide) (by omega)).1, hk.rtPre H h8 hSr, by rw [hdi]; exact f2, R.tablesAt H hk h8 hSr fun t ht ↦ htab t (standard_tables t ht), ?_, hsi, h1, hN⟩
    refine hlent.regionsRo H hk hS h8 hSr (fun r hr h0 ↦ ?_) (List.pairwise_singleton _ _) R (fun t ht ↦ ?_) fun r hr h0 ↦ ?_
    · obtain rfl := List.mem_singleton.mp hr
      exact absurd h0 (by show ¬ (48 : Nat) = 0; decide)
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact standard_pos t' ht'
    · obtain rfl := List.mem_singleton.mp hr
      exact absurd h0 (by show ¬ (48 : Nat) = 0; decide)
  refine call_step (hspec σ' N) hpc hpre hr (fun st' hpc' hsp' hq hr' ↦ ?_) fun st' hr' ha ↦ stop st' (rec_sub standard_callee hr hpc hr' ha)
  obtain ⟨σ'', ev, tb', hpost, hng, hdf, hkl, hfresh, hntt, hev, htb, -⟩ := hq
  rw [hdi] at hpost hntt
  have hlt := evals_lt h1 hN
  refine cont st' σ'' ev tb' (hM.alloc H hAr hSr (o := o) (n := 48) ho (fun q hq ↦ hq) hpost hng hsp' hdf hkl hfresh (bs := [(ev, _), (tb', _)]) ?_ ?_) hpc' hpost.1.1 hntt hr'
  · refine List.nodup_cons.mpr ⟨fun h ↦ ?_, List.nodup_singleton _⟩
    have := congrArg Prod.snd (List.mem_singleton.mp h)
    simp only at this
    omega
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hev.2
    · obtain rfl := List.mem_singleton.mp hb
      exact htb.2

/-- **The call of `standard`.** -/
theorem standard_call (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0)
    (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 8) (R0 : RoAt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 readOnly)
    (hspec : ∀ σ dim, SpecOrAbort (Kraken.label! standardLabel) (StandardPre rt Sr σ dim) (StandardPost rt Sr σ dim)) (hSr : Sr + (recFrame + 8) ≤ S)
    (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 (recFrame + 8) σ' lines' own L st.data) (hpc : st.pc = Kraken.label! standardLabel) (hr : Reaches s0 st)
    (hdi : reg st.data .rdi = fr m0 1504) {N : Nat} (hsi : (reg st.data .rsi).toNat = N) (h1 : 1 ≤ N) (hN : N ≤ 63) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' ev tb', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ'' lines' ((ev, 8 * (nttEvals N).length) :: (tb', tableBytes * N) :: own) (L ++ [(1504, 1552)]) st'.data →
      st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → NttAt st'.data.dmem (fr m0 1504) ev tb' N → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  standard_at (by decide) hE H hAr R0 hspec hSr hM hpc hr hdi hsi h1 hN stop cont

end

end

end ProverAsm.Whir.Rec.Commit
