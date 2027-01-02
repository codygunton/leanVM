import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Cols
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Grow
import ProverAsm.Heavy

/-!
# The claims on the columns, whole

`col_room`: 5841 to 5854, the bus's claims are at 240 with room for 204 more. `all_columns`: 5841 to 5976, with one other end, a refused allocation.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement hiding WordAt
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Bus.X64.BodyKit (KeptAt Home OwnSame own_live own_nodup inRange_lt' clear)
open LeanVM.Parameters LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 2000

section
variable [Host] {rt : Runtime} {S Sr Sf : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {ws : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop} {tt cb To Ti : BitVec 64} {cap : Nat} {cs : List ColumnClaim} {ev : List (List E × List E)}

local notation "ColAt'" => ColAt rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 st.data.dmem ws
local notation "TabAt'" => TabAt rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 st.data.dmem ws

/-- A block of a `Vec` of claims with a capacity. -/
theorem claim_block {v : VecHdr} (h : v.cap ≠ 0) : v.block 56 = [(v.ptr, 56 * v.cap.toNat)] := by
  unfold VecHdr.block
  rw [ite_eq_right h]

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0) (hpl : Placed peCode k)
include H hpl

/-- **Room for the claims.** -/
theorem col_room (U : OutUse rt S Sr Sf σ T pool wp tb cell sc blocks m0 To Ti) (V : ColUse rt S Sr σ T pool wp tb cell sc blocks m0) (hpc : st.pc = Host.addrOf (k + 5841)) (K : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' ((cb, 56 * cap) :: ws) st.data) (hre : Reaches s0 st)
    (C : ClaimsIn ws st.data.dmem (fr m0 320) cb cap cs) (h0 : 0 < cs.length) (hn : cs.length < 2 ^ 32) (w1 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 824) 8 tt.toNat) (w2 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 832) 8 6) (stop : ∀ st', Refused k s0 st' → R st')
    (cont : ∀ st' σ'' cb' cap', TabAt' cb' cap' tt 5854 [] cs σ'' st' → cs.length + 204 ≤ cap' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hcap : cap < 2 ^ 64 := C.capW.1
  have hle := C.le
  have cn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]
  have ln : (BitVec.ofNat 64 cs.length).toNat = cs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have f0 := usize_word C.capW
  have f1 := usize_word C.buf
  have f2 := usize_word C.len
  rw [show off (fr m0 320) 8 = fr m0 328 from (fr_add m0 320 8).symm] at f1
  rw [show off (fr m0 320) 16 = fr m0 336 from (fr_add m0 320 16).symm] at f2
  have hcm : (cb, 56 * cap) ∈ (cb, 56 * cap) :: ws := List.mem_cons_self
  refine go H hpl K okRoom204 [0, 0, BitVec.ofNat 64 cap, cb, BitVec.ofNat 64 cs.length, tt] 0 rfl rfl hpc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) hre trivial
    ⟨by show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 _).toNat; rw [cn]; exact f0, f1, by show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 _).toNat; rw [ln]; exact f2, w1, w2, trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, trivial⟩
  all_goals
    have hf := ule_nat (x := cap - cs.length) (y := 203) G1.conds.1 (sub_nat hle hcap) rfl (by omega) (by decide)
    have o1 : OwnSame ((cb, 56 * cap) :: ws) st.data.dmem s1.data.dmem := Got.held H K G1 rfl
    obtain ⟨g1, g2, g3, g4, g5, -⟩ : ProverAsm.Runtime.WordAt s1.data.dmem (fr m0 240) 8 (BitVec.ofNat 64 cap).toNat ∧ ProverAsm.Runtime.WordAt s1.data.dmem (fr m0 248) 8 cb.toNat ∧ ProverAsm.Runtime.WordAt s1.data.dmem (fr m0 256) 8 (BitVec.ofNat 64 cs.length).toNat ∧
      ProverAsm.Runtime.WordAt s1.data.dmem (fr m0 80) 8 tt.toNat ∧ ProverAsm.Runtime.WordAt s1.data.dmem (fr m0 120) 8 6 ∧ True := G1.words
  swap
  · -- there is room
    have hr : cs.length + 204 ≤ cap := by
      have := hf.not.mp (by decide)
      omega
    rw [cn] at g1
    rw [ln] at g3
    have f : FrSame m0 roomL st.data.dmem s1.data.dmem := FrSame.mono G1.frame rfl
    refine cont s1 σ' cb cap ⟨⟨G1.pc, K1, f.mono rfl, o1.sub fun _ h ↦ List.mem_cons_of_mem _ h, G1.reach⟩, ?_, g4, g5⟩ hr
    have := C.app (l := []) (fun _ h ↦ h) (o1.sub fun _ h ↦ List.mem_cons_of_mem _ h) (fun i hi ↦ o1 _ hcm _ (inRange_lt' (by simp only; omega))) g1 (by rw [← fr_add]; exact g2) (by rw [← fr_add]; exact g3) (by rw [List.length_nil]; omega) hcap C.ptr fun i hi ↦ absurd hi (Nat.not_lt_zero _)
    rwa [List.append_nil] at this
  have hlt : cap ≤ cs.length + 203 := by have := hf.mp rfl; omega
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := G1.regs
  have hc0 : BitVec.ofNat 64 cap ≠ 0 := fun e ↦ by rw [e] at cn; have : 0 = cap := cn; omega
  have hb0 : (⟨BitVec.ofNat 64 cap, cb⟩ : VecHdr).block 56 = [(cb, 56 * cap)] := by rw [claim_block hc0]; simp only [cn]
  refine grow_step H V.reserve U.deep K1 G1.pc.1 G1.reach (fun st' h1 h2 ↦ stop st' (refused_reserve G1.reach G1.pc.1 h1 h2)) (o := 240) (v := ⟨BitVec.ofNat 64 cap, cb⟩) (len := cs.length) (add := 204) (by decide) g1 g2 (fun b hb ↦ by rw [hb0] at hb; rw [List.mem_singleton.mp hb]; exact hcm)
    (by simp only [cn]; exact hle) (by simp only [cn]; omega) (by omega) (a1.trans (frame_ptr H (rs := []) rfl 240)) ((congrArg BitVec.toNat a2).trans ln) ((congrArg BitVec.toNat a3).trans rfl) ((congrArg BitVec.toNat a4).trans rfl) ((congrArg BitVec.toNat a5).trans rfl)
    fun s2 σ2 v K2 A2 b1 b2 hcv hsz hal hby ↦ ?_
  have hv0 : v.cap ≠ 0 := fun e ↦ by rw [e] at hcv; exact absurd hcv (by simp)
  rw [hb0, claim_block hv0, filter_head (own_nodup K)] at K2
  rw [hb0, filter_head (own_nodup K)] at A2
  have hvm : (v.ptr, 56 * v.cap.toNat) ∈ [(v.ptr, 56 * v.cap.toNat)] ++ ws := List.mem_cons_self
  refine go H hpl K2 okRoomR [] 0 rfl rfl (A2.pc.trans G1.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) A2.reach trivial trivial rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl ⟨fun s3 G3 K3 ↦ ?_, trivial⟩
  have f23 : FrSame m0 [] s2.data.dmem s3.data.dmem := FrSame.mono G3.frame rfl
  have o23 := Got.held H K2 G3 rfl
  have f12 : FrSame m0 [(240, 256)] s1.data.dmem s3.data.dmem := frSame_add A2.frame f23 rfl
  have f : FrSame m0 roomL st.data.dmem s3.data.dmem := frSame_add (FrSame.mono (L' := roomL) G1.frame rfl) f12 rfl
  have ho : OwnSame ws st.data.dmem s3.data.dmem := ((o1.sub fun _ h ↦ List.mem_cons_of_mem _ h).trans A2.blocks).trans (o23.sub fun _ h ↦ List.mem_cons_of_mem _ h)
  rw [ln] at g3
  have mb := (own_live K hcm).1
  have hg := copied_get (fun i hi ↦ by rw [o1 _ hcm _ (inRange_lt' (by simp only; omega))]; exact mb i (by simp only; omega)) hby
  refine cont s3 σ2 v.ptr v.cap.toNat ⟨⟨G3.pc, K3, f.mono rfl, ho, G3.reach⟩, ?_, f12.word rfl (by decide) g4, f12.word rfl (by decide) g5⟩ hcv
  have := C.app (l := []) (fun _ h ↦ h) ho (cb' := v.ptr) (fun i hi ↦ ?_) (f23.word rfl (by decide) b1) (by rw [← fr_add]; exact f23.word rfl (by decide) b2) (by rw [← fr_add]; exact f12.word rfl (by decide) g3) (by rw [List.length_nil]; omega) v.cap.isLt ⟨(own_live K2 hvm).2.2.1, hal⟩
    fun i hi ↦ absurd hi (Nat.not_lt_zero _)
  · rwa [List.append_nil] at this
  · exact (o23 _ hvm _ (inRange_lt' (by simp only; omega))).trans ((hg i hi).trans (o1 _ hcm _ (inRange_lt' (by simp only; omega))))

/-- **The claims on all columns**: 5841 to 5976. -/
theorem all_columns (U : OutUse rt S Sr Sf σ T pool wp tb cell sc blocks m0 To Ti) (V : ColUse rt S Sr σ T pool wp tb cell sc blocks m0) (hpc : st.pc = Host.addrOf (k + 5841)) (K : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' ((cb, 56 * cap) :: ws) st.data) (hre : Reaches s0 st)
    (C : ClaimsIn ws st.data.dmem (fr m0 320) cb cap cs) (h0 : 0 < cs.length) (hn : cs.length < 2 ^ 32) (w1 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 824) 8 tt.toNat) (w2 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 832) 8 6) (X : TabIn ws st.data.dmem tt ev) (stop : ∀ st', Refused k s0 st' → R st')
    (cont : ∀ st' σ'' cb' cap' P, ColAt' cb' cap' tt 5 5976 P (colsAt cs ev 6 0) σ'' st' → cs.length + 204 ≤ cap' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine col_room H hpl U V hpc K hre C h0 hn w1 w2 stop fun s1 σ1 cb1 cap1 h1 hc ↦ ?_
  refine go H hpl h1.here.kept okTabs [] 0 rfl rfl h1.here.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h1.here.reach trivial trivial rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl ⟨fun s2 G2 K2 ↦ ?_, trivial⟩
  have f2 : FrSame m0 [(480, 576)] s1.data.dmem s2.data.dmem := FrSame.mono G2.frame rfl
  have o2 : OwnSame ([] ++ (cb1, 56 * cap1) :: ws) s1.data.dmem s2.data.dmem := Got.held H h1.here.kept G2 rfl
  refine tab_loop H hpl U V X (bus := cs) (by omega) stop (fun s3 σ3 P h3 ↦ cont s3 σ3 cb1 cap1 P h3 hc) 5 0 rfl [] σ1 s2 ?_ (fun i hi ↦ ?_) G2.regs.1 G2.regs.2.1
  · rw [colsAt_zero]
    exact ⟨⟨G2.pc, K2, frSame_add h1.here.frame f2 rfl, h1.here.same.trans (o2.sub fun _ hx ↦ List.mem_cons_of_mem _ hx), G2.reach⟩, claims_same h1.claims o2 f2 rfl, f2.word rfl (by decide) h1.w80, f2.word rfl (by decide) h1.w120⟩
  · obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, -⟩ := G2.words
    interval_cases i
    exacts [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]

end

#guard_axioms col_room
#guard_axioms all_columns

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
