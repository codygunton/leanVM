module

public import ProverAsm.Whir.Rec.Kit.Arg
public import ProverAsm.Whir.Rec.Kit.Run
public import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Heavy

/-!
# A walk over the frame and one more region

`walk2`: a walk from a cut whose template names words of the frame (region `0`) and of one more region. `leaf2`: what the cut keeps at a leaf. `names_add`: the names of the buffers after a call that hands
out one block.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f' F n k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st st' : MachineState} {b : BitVec 64}

/-- A template of the frame and one more region. -/
structure TwoRegions (A : Cut2) : Prop where
  vregs : A.vregs = []
  bounds : A.bounds = []
  labels : A.labels = []
  words : ∀ w ∈ A.words, w.n = 8

/-- **A walk from a cut over two regions.** -/
theorem walk2 (hA : TwoRegions A) {code : List Directive} (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hpc : st.pc = Host.addrOf (k + A.i)) (hwf : (A.envAt k g st.data).WFRo) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  refine walk_step hp hw hpc hwf (Cut2.match_of hregs (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_) hal (fun p hp ↦ ?_) fun p hp ↦ ?_) hret hr cont
  · have hx := known_word (hwords w hw) (i := i) (by have := hA.words w hw; omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact hx
  · rw [hA.labels] at hp
    cases hp
  · rw [hA.vregs] at hp
    cases hp
  · rw [hA.bounds] at hp
    cases hp

/-- **What the cut keeps at a leaf of such a walk.** `hb`: region `1` is in the `ProverState` or in held blocks, if the walk writes it. -/
theorem leaf2 (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines own st.data) (hF : 48 ≤ F)
    (hS : F + 8 ≤ S) (hwf : (A.envAt k g st.data).WFRo) (hR : A.regions g = [(rspOf m0 - BitVec.ofNat 64 (F + 8), F + 16 + 8), (b, n)]) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat}
    (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = F + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ F) ∨ (p.1 = 1 ∧ p.2.2 ≤ n ∧ ∀ q, InRange b n q → InRange ps proverStateBytes q ∨ InRegions own q)) :
    CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ' lines own st'.data ∧ FrSame m0 F (F + 8 + 8) (frOf lim) st.data.dmem st'.data.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 = 1 → ¬ InRange b n q) → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have h0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 (F + 8), F + 16 + 8) := congrArg (·[0]?) hR
  have h1 : (A.envAt k g st.data).regions[1]? = some (b, n) := congrArg (·[1]?) hR
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 f' := by
    refine (hl.1.regs .rsp _ hsp).trans ?_
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [Env.base_eq h0, BitVec.ofInt_natCast, show BitVec.ofNat 64 (F + 8) = BitVec.ofNat 64 o + BitVec.ofNat 64 f' by rw [← BitVec.ofNat_add, ho]]
    generalize BitVec.ofNat 64 o = x
    generalize BitVec.ofNat 64 f' = y
    bv_omega
  obtain ⟨k1, k2, k3⟩ := leaf_keep H hAr h hF hS rfl rfl hwf h0 hl.1 hrsp hw fun p hp ↦ (hlim p hp).imp_right fun ⟨h2, h3, h4⟩ ↦
    ⟨by omega, fun b' n' hb ↦ by rw [h2, h1] at hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb); exact ⟨h3, h4⟩⟩
  refine ⟨k1, k2, fun q hq hn ↦ k3 q hq fun p hp h2 b' n' hb hx ↦ ?_⟩
  obtain ⟨h3, h4, -⟩ := (hlim p hp).resolve_left fun h ↦ h2 h.1
  rw [h3, h1] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  refine hn p hp h3 ?_
  unfold InRange
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
  omega

end

/-- **The names of the buffers after a call that hands out one block.** -/
theorem names_add [Kraken.Labels] {S : Nat} {m0 : MachineData} {σ'' : RtState} {d : DataMem} {own B : List (BitVec 64 × Nat)} {ptr : BitVec 64} {n : Nat} {A X Y : List (BitVec 64)}
    (hnd : (A ++ (X ++ Y) ++ B.map (·.1)).Nodup) (hA : ∀ q ∈ A ++ (X ++ Y), ∃ n, (q, n) ∈ own) (hB : ∀ b ∈ B, b ∈ own) (ho : OwnOk S m0 σ'' ((ptr, n) :: own)) (hl : LiveApart σ'' d) :
    (A ++ (X ++ (Y ++ [ptr])) ++ B.map (·.1)).Nodup ∧ ∀ q ∈ A ++ (X ++ (Y ++ [ptr])), ∃ n', (q, n') ∈ (ptr, n) :: own := by
  have hno : ∀ n', (ptr, n') ∉ own := fun n' hm ↦ by
    have he := own_inj ho hl (List.mem_cons_of_mem _ hm) List.mem_cons_self rfl
    exact (List.nodup_cons.mp (own_nodup ho hl)).1 (he ▸ hm)
  have e : A ++ (X ++ (Y ++ [ptr])) = (A ++ (X ++ Y)) ++ [ptr] := by simp only [List.append_assoc]
  rw [e]
  constructor
  · rw [List.append_assoc, List.singleton_append, List.perm_middle.nodup_iff, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, hnd⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨n', hm⟩ := hA _ hm
      exact hno _ hm
    · obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      exact hno b.2 (by rw [← he]; exact hB b hb)
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨n', h⟩ := hA q hq
      exact ⟨n', List.mem_cons_of_mem _ h⟩
    · exact ⟨n, List.mem_singleton.mp hq ▸ List.mem_cons_self⟩

end

end ProverAsm.Whir.Rec.Kit
