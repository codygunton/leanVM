module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.NewRootB

/-!
# A new root: the root written (`nb_step`) and `NewRoot`

From `NB` the code writes the new root (region `13`): `parent` `0`, the middle entry, length `1`,
the old root (region `11`) and the right half (region `12`) its edges `0` and `1`, whose `parent`
and `parent_idx` it sets; the height and the length one more; then the key's entry `PG`. The panic
`.LBB188_344` (the height plus one is `0`) is dead by `LinksX.height_lt`, `.LBB188_345` (the split not
at the root's height) by `PNR`'s `g 90 = g 70`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- A region pointer of `NB`: its base. -/
theorem nb_base {g : Nat → BitVec 64} {d : MachineData} {j b : Nat} {n : Nat}
    (h : (NB.regions g)[j]? = some (g b, n)) : (Sym.ptr j 0).eval (NB.envAt r.k g d) = g b := by
  show (NB.envAt r.k g d).base j + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (env := NB.envAt r.k g d) h]
  exact BitVec.add_zero _

/-- **The new root written** (`NB` to `PG`), the panics dead. -/
theorem nb_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S NB (PNB rt r cj w) g st) :
    Eventually (step1 Host.exe) (r.In S PG (PPG rt r cj w)) st := by
  obtain ⟨h96, ns, nL, nR, nT, v, ⟨hb, hcj, h67, h72, hlo, hhi, h74, h71, hvo⟩, hl, he, hat, hT, hTa,
    hTv, -, hL, hLa, hLh, h9070, hR, hRa, hRh, hRp, h9569, hm1, hm2, hm3, hm4⟩ := hA.p
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hrt0 := hrt
  obtain ⟨-, σ, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -⟩ := hrt0
  set H := (g 70).toNat with hH
  have hHlt : H + 1 < 2 ^ 64 := hl.height_lt hat
  have hRh' : nR.h = H := by rw [hRh, h9070]
  set nb := (g 31, 128 * r.prog.length) ::
    bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++
      (flatBlocks ns ++ (vecBlock 2 (g 91).toNat (g 92).toNat ++ [(g 96, 464)])) with hnb
  set xL : HeapBlock := (nL.a, nL.size)
  set xR : HeapBlock := (nR.a, nR.size)
  set xN : HeapBlock := (g 96, 464)
  have hflat : ∀ y ∈ flatBlocks ns, y ∈ nb := fun y hy =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy))
  have hxN : xN ∈ nb := List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))))
  have hxL : xL ∈ nb := hflat _ (node_mem_flat hL)
  have hxR : xR ∈ nb := hflat _ (node_mem_flat hR)
  have hndF : ∀ y ∈ flatBlocks ns, y ≠ xN := by
    intro y hy he
    have h2 := (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.1
    exact (List.nodup_append.mp h2).2.2 y hy _ (List.mem_append_right _ (List.mem_singleton_self _)) he
  have hdB : ∀ b ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj, ∀ y,
      y ∈ flatBlocks ns ++ (vecBlock 2 (g 91).toNat (g 92).toNat ++ [xN]) → b ≠ y :=
    fun b hb' y hy => (List.nodup_append.mp hnd).2.2 b hb' y hy
  -- the blocks: live, not wrapping, apart
  have hlive : ∀ y ∈ nb, y ∈ σ.live := fun y hy => (how y hy).2.1
  have hnw : ∀ y ∈ nb, NoWrap y.1 y.2 := fun y hy => (hrtσ.2.1.1.2.2 y (hlive y hy)).2.1
  have hlt : ∀ y ∈ nb, y.1.toNat + y.2 < 2 ^ 64 := fun y hy =>
    (hrtσ.2.1.1.2.2 y (hlive y hy)).2.2.2.2.2
  have hpos : ∀ y ∈ nb, 0 < y.2 := fun y hy => (how y hy).1
  have hap : ∀ y ∈ nb, ∀ z ∈ nb, y ≠ z → Apart y.1 y.2 z.1 z.2 := fun y hy z hz hne =>
    ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 (hlive y hy) (hlive z hz) hne
  have hLR : nL ≠ nR := fun he' => h9569 (by rw [← hRa, ← he', hLa])
  have hxLR : xL ≠ xR := fun he' => hLR (hl.toD.eq_of_a hL hR (congrArg Prod.fst he'))
  have hxLN : xL ≠ xN := hndF _ (node_mem_flat hL)
  have hxRN : xR ≠ xN := hndF _ (node_mem_flat hR)
  have hszL := nL.size_ge
  have hszR := nR.size_ge
  -- the regions
  let env := NB.envAt r.k g st.data
  have hb11 : env.regions[11]? = some (g 69, 368) := rfl
  have hb12 : env.regions[12]? = some (g 95, 368) := rfl
  have hb13 : env.regions[13]? = some (g 96, 464) := rfl
  refine At2.walk hr.1 hA (cuts := ccuts) (jt := jt) wNB ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- `.LBB188_344`: the height plus one is `0`
    exfalso
    have hc1 : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 70) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0) = true := hc.1
    rw [Chunk.eq64, Chunk.add64, beq_iff_eq] at hc1
    have := congrArg BitVec.toNat hc1
    rw [toNat_add_one hHlt] at this
    exact absurd this (by simp)
  · -- `.LBB188_345`: the split not at the root's height
    exfalso
    have hc1 : (!CmpOp.apply .eq .W64 (g 90) (g 70)) = true := hc.1
    rw [Chunk.eq64, h9070] at hc1
    simp at hc1
  · -- the new root
    have hso : SameOutside st.data.dmem st'.data.dmem (InLim env limNB) :=
      hm.sameOutside_within hA.wf ww_NB
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    -- the leaf's writes: the frame, the old root's, the right half's and the new root's regions
    have hcls : ∀ a, InLim env limNB a → InLim env [(0, 0, fsz)] a ∨ InRange xL.1 368 a ∨
        InRange xR.1 368 a ∨ InRange xN.1 464 a := by
      intro a ⟨q, hq, b, sz, hbq, h1, h2⟩
      simp only [limNB, List.mem_cons, List.not_mem_nil, or_false] at hq
      have hin : ∀ {b' : BitVec 64} {n' : Nat}, NoWrap b' n' → b = b' → sz = n' →
          b.toNat + 0 ≤ a.toNat → a.toNat < b.toNat + sz → InRange b' n' a :=
        fun {b' n'} hw hb' hs h1 h2 => by
          subst hb' hs
          exact (inRange_iff hw).mpr ⟨by omega, by omega⟩
      rcases hq with rfl | rfl | rfl | rfl
      · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hbq, h1, h2⟩
      · rw [hb11, Option.some.injEq, Prod.mk.injEq] at hbq
        refine .inr (.inl (hin ?_ (hbq.1.symm.trans hLa.symm) hbq.2.symm h1
          (by have := hbq.2; simp only at h2; omega)))
        show nL.a.toNat + 368 ≤ 2 ^ 64
        have : nL.a.toNat + nL.size ≤ 2 ^ 64 := hnw _ hxL
        omega
      · rw [hb12, Option.some.injEq, Prod.mk.injEq] at hbq
        refine .inr (.inr (.inl (hin ?_ (hbq.1.symm.trans hRa.symm) hbq.2.symm h1
          (by have := hbq.2; simp only at h2; omega))))
        show nR.a.toNat + 368 ≤ 2 ^ 64
        have : nR.a.toNat + nR.size ≤ 2 ^ 64 := hnw _ hxR
        omega
      · rw [hb13, Option.some.injEq, Prod.mk.injEq] at hbq
        exact .inr (.inr (.inr (hin (hnw _ hxN) hbq.1.symm hbq.2.symm h1
          (by have := hbq.2; simp only at h2; omega))))
    have hW : ∀ y ∈ [xL, xR, xN], y ∈ nb := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact hxL
      · exact hxR
      · exact hxN
    have hRW : ∀ a, InLim env limNB a → scratchRet r.m0 S a ∨ InRegions [xL, xR, xN] a := by
      intro a h
      rcases hcls a h with h | h | h | h
      · exact .inl (Coll.lim0_scratch hr.2 hS hA rfl h)
      · exact .inr ⟨xL, by simp, inRange_le h hszL⟩
      · exact .inr ⟨xR, by simp, inRange_le h hszR⟩
      · exact .inr ⟨xN, by simp, h⟩
    -- a byte of a held block outside the written windows is kept
    have hkeep : ∀ y ∈ nb, ∀ t < y.2, (y = xL → 368 ≤ t) → (y = xR → 368 ≤ t) → y ≠ xN →
        st'.data.dmem.get? (y.1 + BitVec.ofNat 64 t) = st.data.dmem.get? (y.1 + BitVec.ofNat 64 t) := by
      intro y hy t ht hyL hyR hyN
      refine hso _ fun h => ?_
      have hyt : (y.1 + BitVec.ofNat 64 t).toNat = y.1.toNat + t :=
        toNat_add_ofNat _ _ (by have := hlt y hy; omega)
      have win : ∀ z ∈ nb, ∀ n, n ≤ z.2 → (y = z → n ≤ t) → ¬InRange z.1 n (y.1 + BitVec.ofNat 64 t) := by
        intro z hz n hn hyz hin
        by_cases hyz' : y = z
        · subst hyz'
          have := hyz rfl
          rw [inRange_iff (by have := hnw y hy; unfold NoWrap at this; omega), hyt] at hin
          omega
        · exact not_inRange_of_apart (hnw y hy) (hnw z hz) (hap y hy z hz hyz') ht
            (inRange_le hin hn)
      rcases hcls _ h with h | h | h | h
      · exact live_off_stack hr.2 hnf (hlive y hy) ht (Coll.lim0_scratch hr.2 hS hA rfl h)
      · exact win xL hxL 368 hszL hyL h
      · exact win xR hxR 368 hszR hyR h
      · exact win xN hxN 464 (le_refl _) (fun he' => absurd he' hyN) h
    -- the runtime and `bytecode.blocks`
    have hrt' := Coll.RtIn.write hr.2 hrt hso hk hm.df fun a h => (hRW a h).imp id fun ⟨y, hy, hin⟩ =>
      ⟨y, hW y hy, hin⟩
    have hagB : AgreeBlks ((g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj) st.data.dmem
        st'.data.dmem := by
      intro b hb' t ht
      refine agree_other hr.2 hrt hW hso hRW (b := b) (List.mem_append_left _ hb') (fun hbW => ?_)
        b (List.mem_singleton_self _) t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbW
      rcases hbW with rfl | rfl | rfl
      · exact hdB _ hb' _ (List.mem_append_left _ (node_mem_flat hL)) rfl
      · exact hdB _ hb' _ (List.mem_append_left _ (node_mem_flat hR)) rfl
      · exact hdB _ hb' _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_singleton_self _))) rfl
    have hbk := blkG_of hb hagB hrt'
    -- the new nodes
    set e : Nat × Nat × Nat × Nat := ((g 94).toNat, (g 91).toNat, (g 92).toNat, (g 93).toNat)
    set ns' := nrCfg ns (g 96) H e (g 69) (g 95) with hns'
    have hN : ∀ m ∈ ns, m.a ≠ g 96 := fun m hm hma => by
      have hy := hflat _ (node_mem_flat hm)
      have hne := hndF _ (node_mem_flat hm)
      exact base_ne_of_apart (hap _ hy _ hxN hne) (hpos _ hy) (hpos _ hxN) hma
    have hlinks : Links ns' (g 96) (H + 1) :=
      nrCfg_links hl hR hRa hRh' (fun h => h9569 h) hN h96
    -- the new root's words
    have hu : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 464 →
        (∀ t < 8, findWrite 13 (o + t) wNB.S2.mem = some (v, t)) →
        UsizeAt st'.data.dmem (off (g 96) o) (v.eval env).toNat := fun ho hw =>
      ProverAsm.Bus.X64.usizeAt_of_bytes (ProverAsm.Bus.X64.word_at hm hb13 ho hw)
    have e11 : (Sym.ptr 11 0).eval env = g 69 := nb_base (r := r) rfl
    have e12 : (Sym.ptr 12 0).eval env = g 95 := nb_base (r := r) rfl
    have e13 : (Sym.ptr 13 0).eval env = g 96 := nb_base (r := r) rfl
    have hlen2 : ∀ t < 2, st'.data.dmem.get? (g 96 + BitVec.ofNat 64 362 + BitVec.ofNat 64 t) =
        some (byteOf ((Sym.lit 1).eval env) t) := by
      intro t ht
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem 13 _ _ hb13 (362 + t) (by omega)]
      unfold memByte
      rw [nb_len t ht]
    have hword1 : ∀ {b : BitVec 64}, (∀ t < 2, st'.data.dmem.get? (b + BitVec.ofNat 64 t) =
        some (byteOf ((Sym.lit 1).eval env) t)) → WordAt st'.data.dmem b 2 1 := fun {b} h2 => by
      refine ⟨fun i hi => by rw [h2 i hi]; rfl, ?_⟩
      show ((List.range 2).map fun i ↦
        ((st'.data.dmem.get? (b + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum = 1
      rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2 0 (by omega),
        h2 1 (by omega), Option.getD_some]
      show (byteOf (BitVec.ofNat 64 1) 0).toNat * 256 ^ 0 +
        ((byteOf (BitVec.ofNat 64 1) 1).toNat * 256 ^ 1 + 0) = 1
      decide
    have hword0 : ∀ {b : BitVec 64}, (∀ t < 2, st'.data.dmem.get? (b + BitVec.ofNat 64 t) =
        some (byteOf ((Sym.lit 0).eval env) t)) → WordAt st'.data.dmem b 2 0 := fun {b} h2 => by
      refine ⟨fun i hi => by rw [h2 i hi]; rfl, ?_⟩
      show ((List.range 2).map fun i ↦
        ((st'.data.dmem.get? (b + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum = 0
      rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2 0 (by omega),
        h2 1 (by omega), Option.getD_some]
      show (byteOf (BitVec.ofNat 64 0) 0).toNat * 256 ^ 0 +
        ((byteOf (BitVec.ofNat 64 0) 1).toNat * 256 ^ 1 + 0) = 0
      decide
    have hrootAt : (rootNode (g 96) H e (g 69) (g 95)).At st'.data.dmem := by
      have hpar : UsizeAt st'.data.dmem (g 96) 0 := by
        have : UsizeAt st'.data.dmem (off (g 96) 0) 0 := hu (by omega) nb_par
        simpa only [off, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using this
      refine ⟨by simp [rootNode], hword1 hlen2, hpar, fun h => absurd rfl h, fun i hi => ?_,
        fun h => absurd h (by simp [rootNode]), fun _ => ⟨rfl, fun j hj => ?_⟩⟩
      · obtain rfl : i = 0 := by simp only [rootNode, List.length_singleton] at hi; omega
        exact ⟨hu (by omega) nb_key, hu (by omega) nb_cap, hu (by omega) nb_ptr, hu (by omega) nb_vlen,
          hm1, hm2⟩
      · simp only [rootNode, List.length_cons, List.length_nil] at hj
        match j, hj with
        | 0, _ => have := hu (o := 368) (by omega) nb_e0; rw [e11] at this; exact this
        | 1, _ => have := hu (o := 376) (by omega) nb_e1; rw [e12] at this; exact this
    -- the old root's and the right half's `parent`, `parent_idx`
    have hsetP : ∀ {n : FNode} {j pi : Nat} (hn : n ∈ ns), (n.a, n.size) ∈ nb → env.regions[j]? = some (n.a, 368) →
        (∀ t < 368, (t < 8 ∨ (360 ≤ t ∧ t < 362)) ∨ findWrite j t wNB.S2.mem = none) →
        (∀ t < 8, findWrite j (0 + t) wNB.S2.mem = some (.ptr 13 0, t)) →
        (∀ t < 2, findWrite j (360 + t) wNB.S2.mem = some (.lit pi, t)) →
        ((n.a, n.size) = xL → n = nL) → ((n.a, n.size) = xR → n = nR) → (n.a, n.size) ≠ xN →
        (pi = 0 ∨ pi = 1) →
        ({ n with p := g 96, pi := pi } : FNode).At st'.data.dmem := by
      intro n j pi hn hxn hbj hfw hwp hwpi hnL hnR hnN hpi
      have hsz := n.size_ge
      refine (hat n hn).setParent (fun t ht h8 ht2 => ?_) ?_ fun _ => ?_
      · by_cases h368 : t < 368
        · rw [hm.mem j _ _ hbj t h368]
          unfold memByte
          rcases hfw t h368 with h | h
          · omega
          · rw [h]; rfl
        · exact hkeep _ hxn t ht (fun _ => by omega) (fun _ => by omega) hnN
      · have := ProverAsm.Bus.X64.usizeAt_of_bytes (ProverAsm.Bus.X64.word_at hm hbj (off := 0)
          (by omega) hwp)
        rw [e13] at this
        simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using this
      · have h2 : ∀ t < 2, st'.data.dmem.get? (n.a + BitVec.ofNat 64 360 + BitVec.ofNat 64 t) =
            some (byteOf ((Sym.lit pi).eval env) t) := by
          intro t ht
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem j _ _ hbj (360 + t) (by omega)]
          unfold memByte
          rw [hwpi t ht]
        rcases hpi with rfl | rfl
        · exact hword0 h2
        · exact hword1 h2
    have hLAt : ({ nL with p := g 96, pi := 0 } : FNode).At st'.data.dmem :=
      hsetP hL hxL (by rw [hLa]; exact hb11) nb_lo nb_lp nb_lpi (fun _ => rfl)
        (fun h => absurd h hxLR) hxLN (.inl rfl)
    have hRAt : ({ nR with p := g 96, pi := 1 } : FNode).At st'.data.dmem :=
      hsetP hR hxR (by rw [hRa]; exact hb12) nb_ro nb_rp nb_rpi (fun h => absurd h.symm hxLR)
        (fun _ => rfl) hxRN (.inr rfl)
    have hatN : ∀ m ∈ ns', m.At st'.data.dmem := by
      intro m hm'
      rcases List.mem_cons.mp hm' with rfl | hm'
      · exact hrootAt
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
        unfold nrUpd
        split
        · rename_i h1
          obtain rfl : m = nL := hl.toD.eq_of_a hm hL (h1.trans hLa.symm)
          exact hLAt
        · split
          · rename_i h1 h2
            obtain rfl : m = nR := hl.toD.eq_of_a hm hR (h2.trans hRa.symm)
            exact hRAt
          · rename_i h1 h2
            have hxm := hflat _ (node_mem_flat hm)
            refine (hat m hm).congr fun b hb' t ht => ?_
            rw [List.mem_singleton] at hb'
            subst hb'
            refine hkeep _ hxm t ht (fun he' => absurd (congrArg Prod.fst he') (by
                show ¬m.a = nL.a; rw [hLa]; exact h1)) (fun he' => absurd (congrArg Prod.fst he') (by
                show ¬m.a = nR.a; rw [hRa]; exact h2)) (hndF _ (node_mem_flat hm))
    -- the ghosts at `PG`
    let g' := gOf σNBG env
    have e69 : g' 69 = g 96 := e13
    have e70 : g' 70 = g 70 + 1#64 := by
      show BinOp.apply .add .W64 (g 70) (BitVec.ofNat 64 1) = _
      rw [Chunk.add64]
    have e71 : g' 71 = g 71 + 1#64 := by
      show BinOp.apply .add .W64 (g 71) (BitVec.ofNat 64 1) = _
      rw [Chunk.add64]
    have hw14 : w - loW cj ≤ 2 ^ 14 := by simp only [hiW, loW] at hhi ⊢; omega
    have h71' : (g' 71).toNat = (g 71).toNat + 1 := by
      rw [e71, toNat_add_one (by omega)]
    have h70' : (g' 70).toNat = H + 1 := by rw [e70, toNat_add_one hHlt]
    have e85 : g' 85 = g 80 + BitVec.ofNat 64 (96 + 24 * (g 79).toNat) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 80) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (g 79) (BinOp.apply .mul .W64 (g 79) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 96) = _
      rw [Chunk.add64, Chunk.add64, Chunk.mul64, Chunk.add64, Chunk.mul64]
      exact ent_addr _ _
    have hgk : ∀ j ∈ blkGhosts ++ [31, 67, 72, 74, 79, 80], g' j = g j := by
      intro j hj
      simp only [blkGhosts, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> rfl
    have hbk' : BlkG rt r cj (flatBlocks ns') g' st'.data := by
      refine blkG_ghosts (fun j hj => hgk j (List.mem_append_left _ hj)) (Chunk.BlkG.perm hbk ?_)
      rw [hns', flatBlocks_nrCfg]
      exact List.perm_append_comm.trans
        ((List.perm_append_singleton xN (vecBlock 2 (g 91).toNat (g 92).toNat)).append_right _)
    have hvo' : VecsOk ns' (w - 1 - loW cj) := by
      intro m hm' x hx
      rcases List.mem_cons.mp hm' with rfl | hm'
      · simp only [rootNode, List.mem_singleton] at hx
        subst hx
        exact ⟨hm3, hm4⟩
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
        rw [(nrUpd_keep m).2.2] at hx
        exact hvo m hm x hx
    have hP : PPG rt r cj w g' st'.data := by
      refine ⟨ns', nrUpd (g 69) (g 95) (g 96) nT, v, ⟨hbk', hcj, ?_, ?_, hlo.le, hhi, ?_, ?_, ?_,
        hvo'.mono (by omega)⟩, hlo, hvo', List.mem_cons_of_mem _ (List.mem_map_of_mem hT), ?_, ?_, ?_⟩
      · rw [hgk 67 (by simp)]; exact h67
      · rw [hgk 72 (by simp), hgk 31 (by simp)]; exact h72
      · rw [hgk 74 (by simp), hgk 31 (by simp)]; exact h74
      · rw [e69, h70', h71']
        exact .inr ⟨hlinks, hatN, by rw [hns', entries_nrCfg, he]⟩
      · rw [h71']; omega
      · rw [nrUpd_a, hgk 80 (by simp)]; exact hTa
      · rw [(nrUpd_keep nT).2.2, hgk 79 (by simp)]; exact hTv
      · rw [e85, hgk 80 (by simp), hgk 79 (by simp)]
    refine .done _ ⟨g', hA.next (B := PG) hm hpc (σ := σNBG) (p := 11) (lim := limNB) ok_NBG ?_
      (fun q hq => ?_) (fun q hq => by cases hq) (fun a h => ?_) hP⟩
    · have hTs := nT.size_ge
      have hi11 : (g 79).toNat < 11 := by
        have := (hat nT hT).1
        have := (List.getElem?_eq_some_iff.mp hTv).1
        omega
      refine Coll.fresh_blk hr.2 hS hA (by decide +kernel) (B := PG) rfl (by decide)
        (fun j hj => by interval_cases j <;> rfl) hrt (hflat _ (node_mem_flat hT))
        (o := 96 + 24 * (g 79).toNat) (n := 24) (by simp only; omega) (by decide) ?_ hk
      show some (g' 85, 24) = _
      rw [e85, hTa]
    · change q ∈ [(entS, 11, (-96 : Int))] at hq
      rw [List.mem_singleton] at hq
      subst hq
      show entS.eval (PG.envAt r.k g' st'.data) =
        (PG.envAt r.k g' st'.data).base 11 + BitVec.ofInt 64 (-96)
      rw [Env.base_eq (env := PG.envAt r.k g' st'.data) (b := g' 85) (n := 24) rfl]
      have hE : entS.eval (PG.envAt r.k g' st'.data) = entS.eval env := rfl
      have h85 : g' 85 = entS.eval env + BitVec.ofNat 64 96 := by
        show BinOp.apply .add .W64 _ _ = _
        rw [Chunk.add64]
        rfl
      rw [hE, h85, BitVec.add_assoc, show BitVec.ofNat 64 96 + BitVec.ofInt 64 (-96) = 0 by decide]
      exact (BitVec.add_zero _).symm
    · rcases h with h | h
      · rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) cov_NBG
            (inLim_append.mpr (.inl h)))
        · rcases hcls a h with h | h | h | h
          · exact .inl (covered_all (ex := []) (fun _ _ => rfl) cov_NBG (inLim_append.mpr (.inr h)))
          · obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange (hnw _ hxL) (inRange_le h hszL)
            exact .inr ((how _ hxL).2.2 t ht)
          · obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange (hnw _ hxR) (inRange_le h hszR)
            exact .inr ((how _ hxR).2.2 t ht)
          · obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange (hnw _ hxN) h
            exact .inr ((how _ hxN).2.2 t ht)
      · exact .inr h

/-- **A new root**: from `NR` to the key's entry, or `handle_alloc_error` on the allocation's
failure. -/
theorem new_root (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S) (hmal : MallocSpec rt Sc) :
    NewRoot rt S := by
  intro r hr cj w g st hA
  refine Eventually.bind (nr_nc hr hS hA) fun st1 ⟨g1, hA1⟩ => ?_
  refine Eventually.bind (nc_nm hr hS hSc hmal hA1) fun st2 ⟨g2, hA2⟩ => ?_
  refine Eventually.bind (nm_step hr hS hA2) fun st3 h3 => ?_
  rcases h3 with h3 | ⟨g3, hA3⟩
  · exact .done _ (.inl h3)
  · exact (nb_step hr hS hA3).mono fun _ h => .inr h

end

end

#guard_axioms new_root

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
