module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Push

/-!
# `drift::sort`: the merge loop's head

`mh_step`: from `mh`, the push (`ps`) when the top's depth is below the next run's, else `mh2` with
the top's index (ghost 50). The merges' facts: `PMh2`; a merge's state `Mrg` (the slice holding
`W ++ X ++ Y ++ N ++ R`, `X` the top run, `Y` the previous one); a merge done, `DoneM`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv RegsOk BornApart)

set_option Elab.async false

@[expose] public section

theorem frameCut_mh2 : FrameCut mh2 := ⟨rfl, fun q hq => by simpa [mh2, mcut] using hq⟩
theorem frameCut_ql : FrameCut ql := ⟨rfl, fun q hq => by simpa [ql, mcut] using hq⟩
theorem frameCut_qr : FrameCut qr := ⟨rfl, fun q hq => by simpa [qr, mcut] using hq⟩
theorem frameCut_cp : FrameCut cp := ⟨rfl, fun q hq => by simpa [cp, mcut] using hq⟩
theorem frameCut_ts : FrameCut ts := ⟨rfl, fun q hq => by simpa [ts, mcut] using hq⟩
theorem frameCut_mc : FrameCut mc := ⟨rfl, fun q hq => by simpa [mc, mcut] using hq⟩
theorem frameCut_md : FrameCut md := ⟨rfl, fun q hq => by simpa [md, mcut] using hq⟩
theorem frameCut_mu : FrameCut mu := ⟨rfl, fun q hq => by simpa [mu, mcut] using hq⟩
theorem frameCut_mf : FrameCut mf := ⟨rfl, fun q hq => by simpa [mf, mcut] using hq⟩

/-- **The facts at `mh2`**: the loop's state, the top's index (ghost 50) one below the stack's
length, two entries or more. -/
def PMh2 (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ ∃ W N R rs ds,
    Loop m0 xs eager W (N ++ R) rs ds (g 25).toNat d.dmem ∧
    RunOk (reg m0 .rcx).toNat eager (g 33).toNat N ∧ (N = [] → R = []) ∧
    (N = [] → (g 49).toNat = 0) ∧ (g 23).toNat = W.length ∧ (g 50).toNat + 1 = rs.length ∧
    2 ≤ rs.length

/-- **A merge's state**: the slice holds `W ++ X ++ Y ++ N ++ R`; `W` the runs `rs` on the stack below
the top (ghost 50 their count), the bottom one `1`, in the frame; `X` the top run's entries (52 their
count), `Y` the previous run's (53), 54 their sum, 23 their end; the next run `N`; `H W X Y`. -/
def Mrg (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : DataMem)
    (H : List Ent → List Ent → List Ent → Prop) : Prop :=
  ∃ W X Y N R rs ds, ElemsAt EntAt 32 d (reg m0 .rdi) (W ++ X ++ Y ++ N ++ R) ∧
    (W ++ X ++ Y ++ N ++ R).Perm xs ∧ RunsAt (reg m0 .rcx).toNat eager rs W ∧
    rs.head? = some 1 ∧ StackAt d (rspOf m0 - BitVec.ofNat 64 F) rs ds ∧ DepthsOk ds ∧
    RunOk (reg m0 .rcx).toNat eager (g 33).toNat N ∧ (N = [] → R = []) ∧
    (N = [] → (g 49).toNat = 0) ∧ (g 23).toNat = W.length + X.length + Y.length ∧
    (g 50).toNat = rs.length ∧ (g 52).toNat = X.length ∧ (g 53).toNat = Y.length ∧
    (g 54).toNat = X.length + Y.length ∧ H W X Y

/-- **A merge done**: the slice holds `W ++ Z ++ N ++ R`, the merged run's entries `Z` (54 their
count); the rest as in `Mrg`. -/
def DoneM (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∃ W Z N R rs ds, ElemsAt EntAt 32 d (reg m0 .rdi) (W ++ Z ++ N ++ R) ∧ (W ++ Z ++ N ++ R).Perm xs ∧
    RunsAt (reg m0 .rcx).toNat eager rs W ∧ rs.head? = some 1 ∧
    StackAt d (rspOf m0 - BitVec.ofNat 64 F) rs ds ∧ DepthsOk ds ∧
    RunOk (reg m0 .rcx).toNat eager (g 33).toNat N ∧ (N = [] → R = []) ∧
    (N = [] → (g 49).toNat = 0) ∧ (g 23).toNat = W.length + Z.length ∧ (g 50).toNat = rs.length ∧
    (g 54).toNat = Z.length

/-- The merge's start, the slice's entry `W.length` (ghost 55). -/
abbrev StartAt (m0 : MachineData) (g : Nat → BitVec 64) (W : List Ent) : Prop :=
  g 55 = reg m0 .rdi + BitVec.ofNat 64 (32 * W.length)

/-- The ghosts a merge's steps keep: the scan (23) and the stack's length below the top (50). -/
abbrev KeepM (g g' : Nat → BitVec 64) : Prop := g' 23 = g 23 ∧ g' 50 = g 50

/-- A merge's end at `mh`: the scan kept, the stack's length (26) the one below the merged top. -/
abbrev ToMh (g g' : Nat → BitVec 64) : Prop := g' 23 = g 23 ∧ g' 26 = g 50

theorem KeepM.trans {g g1 g2 : Nat → BitVec 64} (h1 : KeepM g g1) (h2 : KeepM g1 g2) : KeepM g g2 :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem ToMh.keep {g g1 g2 : Nat → BitVec 64} (h1 : KeepM g g1) (h2 : ToMh g1 g2) : ToMh g g2 :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- **A merge with one run in place** is done. -/
theorem Mrg.done {m0 : MachineData} {xs : List Ent} {eager : Bool} {g : Nat → BitVec 64}
    {d : DataMem} {H : List Ent → List Ent → List Ent → Prop} (h : Mrg m0 xs eager g d H) :
    DoneM m0 xs eager g d := by
  obtain ⟨W, X, Y, N, R, rs, ds, hv, hp, hW, hhd, hst, hds, hN, hNR, hN49, h23, h50, -, -, h54, -⟩ := h
  exact ⟨W, X ++ Y, N, R, rs, ds, by simpa only [List.append_assoc] using hv,
    by simpa only [List.append_assoc] using hp, hW, hhd, hst, hds, hN, hNR, hN49,
    by simp only [List.length_append]; omega, h50, by simp only [List.length_append]; omega⟩

/-- A merge done has the bottom run below it. -/
theorem DoneM.one_le {m0 : MachineData} {xs : List Ent} {eager : Bool} {g : Nat → BitVec 64}
    {d : DataMem} (h : DoneM m0 xs eager g d) : 1 ≤ (g 50).toNat := by
  obtain ⟨-, -, -, -, rs, -, -, -, -, hhd, -, -, -, -, -, -, h50, -⟩ := h
  cases rs with
  | nil => cases hhd
  | cons _ _ => rw [h50]; simp

/-! ## The stack in the frame -/

/-- A byte the frame holds, loaded. -/
theorem load_byte [Kraken.Labels] {E : Env} {r : Nat} {b : BitVec 64} {n off v : Nat}
    (hb : E.regions[r]? = some (b, n)) (h : BytesAt E.mem0 (b + BitVec.ofNat 64 off) [UInt8.ofNat v])
    (hv : v < 256) : E.load r off 1 = BitVec.ofNat 64 v := by
  rw [Env.load_of_bytesAt (n := 1) (bs := [UInt8.ofNat v]) rfl (by rw [Env.base_eq hb]; exact h), ofBytes_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.ofBytes, Nat.mod_eq_of_lt hv]

/-- `8 i` in 64 bits, for a small index. -/
theorem mul8_toNat {x : BitVec 64} (h : x.toNat < 2 ^ 60) :
    (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)).toNat = 8 * x.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- A byte compare of small values. -/
theorem ult8 {x y : BitVec 64} (hx : x.toNat < 256) (hy : y.toNat < 256) :
    CmpOp.apply .ult .W8 x y = decide (x.toNat < y.toNat) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]

/-- The stack below its top. -/
theorem StackAt.take {d : DataMem} {b : BitVec 64} {rs ds : List Nat} (h : StackAt d b rs ds) (j : Nat) :
    StackAt d b (rs.take j) (ds.take j) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  have hi' : i < rs.length := by simp at hi; omega
  have hj : i < j := by simp at hi; omega
  rw [List.getElem_take]
  obtain ⟨h1, h2⟩ := h.2 i hi'
  refine ⟨h1, ?_⟩
  rwa [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, ← List.getD_eq_getElem?_getD]

theorem DepthsOk.take {ds : List Nat} (h : DepthsOk ds) (j : Nat) : DepthsOk (ds.take j) :=
  ⟨fun x hx => h.1 x (List.mem_of_mem_take hx), by
    rw [List.drop_take]
    exact h.2.sublist (List.take_sublist _ _)⟩

/-- **The top's depth**, `ds`'s last, below the next run's: a stack of at most `65` entries. -/
theorem DepthsOk.length_lt {ds : List Nat} {x : Nat} (h : DepthsOk ds) (h2 : 2 ≤ ds.length)
    (hx : x ≤ 64) (hl : ds.getLastD 0 < x) : ds.length < 66 := by
  have hne : ds ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : ∀ a ∈ ds.drop 1, a ≤ ds.getLastD 0 := by
    intro a ha
    have hd1 : (ds.drop 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, ← List.getLast_drop (i := 1) hd1]
    rw [← List.dropLast_append_getLast hd1] at ha
    rcases List.mem_append.mp ha with ha | ha
    · have := List.pairwise_append.mp (by rw [List.dropLast_append_getLast hd1]; exact h.2 :
        ((ds.drop 1).dropLast ++ [(ds.drop 1).getLast hd1]).Pairwise (· < ·))
      exact Nat.le_of_lt (this.2.2 a ha _ (List.mem_singleton_self _))
    · rw [List.mem_singleton.mp ha]; exact Nat.le_refl _
  have := ProverAsm.Model.Sort.Drift.length_le_of_lt (lo := 0) (B := 64) (ds := ds.drop 1 ++ [x])
    (List.pairwise_append.mpr ⟨h.2, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; exact Nat.lt_of_le_of_lt (hlast a ha) hl⟩)
    fun a ha => ⟨Nat.zero_le _, by
      rcases List.mem_append.mp ha with ha | ha
      · exact h.1 a (List.mem_of_mem_drop ha)
      · rw [List.mem_singleton.mp ha]; exact hx⟩
  simp only [List.length_append, List.length_drop, List.length_singleton] at this
  omega

/-- **The top run and the previous one**: the stack below the top, its runs' entries `W'`; the top's
entries `X`, the previous run's `Y`. -/
theorem split_top {kk : Nat} {eager : Bool} {W : List Ent} {rs : List Nat} {prev i : Nat}
    (hruns : RunsAt kk eager (rs ++ [prev]) W) (hhd : (rs ++ [prev]).head? = some 1)
    (hi : i + 1 = rs.length) (h1 : 1 ≤ i) :
    ∃ W' X Y, W = W' ++ X ++ Y ∧ RunsAt kk eager (rs.take i) W' ∧ (rs.take i).head? = some 1 ∧
      RunOk kk eager rs[i] X ∧ RunOk kk eager prev Y := by
  have e0 : rs = rs.take i ++ [rs[i]] := by
    rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
  have e : rs ++ [prev] = rs.take i ++ [rs[i], prev] :=
    calc rs ++ [prev] = (rs.take i ++ [rs[i]]) ++ [prev] := by rw [← e0]
      _ = _ := List.append_assoc _ _ _
  rw [e] at hruns hhd
  obtain ⟨W', XY, rfl, hW', hXY⟩ := runsAt_append.mp hruns
  obtain ⟨X, Y, rfl, hX, hY⟩ := runsAt_two.mp hXY
  refine ⟨W', X, Y, (List.append_assoc _ _ _).symm, hW', ?_, hX, hY⟩
  rwa [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by simp; omega))] at hhd

section
variable [Kraken.Labels] {E : Env} {b : BitVec 64} {rs ds : List Nat}

/-- **The top's depth**, read from the frame at the stack's length. -/
theorem load_depth (hb : E.regions[0]? = some (b, 792)) (h : StackAt E.mem0 b rs ds) (hd : DepthsOk ds)
    {n : Nat} (hn : ds.length = n + 1) : E.load 0 (141 + (n + 1)) 1 = BitVec.ofNat 64 (ds.getLastD 0) := by
  have hi : n < rs.length := by rw [← h.1]; omega
  have hl : ds.getLastD 0 = ds.getD n 0 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, hn]
    rfl
  have hv : ds.getD n 0 ≤ 64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hd.1 _ (List.getElem_mem _)
  rw [hl, show 141 + (n + 1) = 142 + n by omega]
  exact load_byte hb (h.2 n hi).2 (by omega)

/-- **The top run's encoding**, read from the frame at its index (ghost 50). -/
theorem load_top (hb : E.regions[0]? = some (b, 792)) (h : StackAt E.mem0 b rs ds) {i : Nat}
    (hi : i < rs.length) (h50 : (E.vars 50).toNat = i) (h66 : i < 66) :
    topS.eval E = BitVec.ofNat 64 rs[i] := by
  show E.load 0 (208 + (BinOp.apply .mul .W64 (E.vars 50) (BitVec.ofNat 64 8)).toNat) 8 = _
  rw [mul8_toNat (by omega), h50]
  exact ProverAsm.Bus.X64.Coarsen.load_usize hb (h.2 i hi).1

end

/-! ## The merge loop's head -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **From `mh`**: the push when the top's depth is below the next run's, else `mh2`. -/
theorem mh_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g' st' ∧
        g' 23 = g 23) ∨
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mh2 (Pq rt σ S m0 mh2 (PMh2 m0 xs eager)) g' st' ∧
        g' 23 = g 23 ∧ g' 50 = BinOp.apply .sub .W64 (g 26) (BitVec.ofNat 64 1)) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, -, hmg, h49, W, N, R, rs, ds, ⟨hv, hperm, hruns, hhd, hst, hds⟩, hN, hNR, h23,
    h26, hN49, h2⟩ := hA.p
  have hlen : (W ++ (N ++ R)).length = xs.length := hperm.length_eq
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := mh) (r := 1) (j := 18) (n := 8) rfl] at this
  have hr0 : (mh.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by
    rw [← e17]; rfl
  have hle := hds.length_le
  have hds1 := hst.1
  obtain ⟨n, hn⟩ : ∃ n, ds.length = n + 1 := ⟨ds.length - 1, by omega⟩
  have hdep := load_depth hr0 hst hds hn
  have h26' : (g 26).toNat = n + 1 := by rw [h26, ← hds1, hn]
  have hkeep : ∀ {Sy : SState} {s : MachineState} {B : Cut2} {σ' : List (Nat × Sym)},
      Match (mh.envAt k g st.data) Sy s.data → edgeOkF 18 σ' mh B 2 Sy (writable mh) = true →
      StackKept Sy = true →
      ElemsAt EntAt 32 s.data.dmem (reg m0 .rdi) (W ++ (N ++ R)) ∧
        StackAt s.data.dmem (rspOf m0 - BitVec.ofNat 64 F) rs ds := by
    intro Sy s B σ' hm hok hs
    obtain ⟨hww, -⟩ := Kit.ww_of_edgeOkF hok
    exact ⟨Kit.v_leaf hb hS hA frameCut_mh rfl hm hww hlen hv, stackAt_leaf hm hr0 hs hst hds⟩
  obtain ⟨s0, s1, -⟩ := wMerge_stack
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMh ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf [] (mh.envAt k g st.data), ?_, rfl⟩),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf σMh2 (mh.envAt k g st.data), ?_, rfl, rfl⟩), trivial⟩
  · -- the top's depth below the next run's: the push
    have hc1 : CmpOp.apply .ult .W8 ((mh.envAt k g st.data).load 0 (141 + (g 26).toNat) 1) (g 49) = true :=
      hc.1
    have hl64 : ds.getLastD 0 ≤ 64 := by
      have hne : ds ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
      exact hds.1 _ (List.getLast_mem hne)
    rw [h26', hdep, ult8 (by rw [BitVec.toNat_ofNat]; omega) (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), decide_eq_true_eq] at hc1
    have h66 := hds.length_lt (by omega) h49 hc1
    obtain ⟨hv', hst'⟩ := hkeep hm okMhPs s0
    refine leaf0b hb hS hA frameCut_mh frameCut_ps rfl rfl rfl rfl (by decide) hm hpc okMhPs e17 e18
      (fun q hq => ?_) ⟨hmg, h49, W, N, R, rs, ds, ⟨hv', hperm, hruns, hhd, hst', hds⟩, hN, hNR, h23, h26,
        hN49, .inr hc1⟩
    simp only [ps, mcut, List.mem_singleton] at hq
    subst hq
    show (g 26).toNat < 66
    omega
  · -- else `mh2`, the top's index
    obtain ⟨hv', hst'⟩ := hkeep hm okMhMh2 s1
    have h50 : (gOf σMh2 (mh.envAt k g st.data) 50).toNat = n := by
      show (BinOp.apply .sub .W64 (g 26) (BitVec.ofNat 64 1)).toNat = n
      rw [ProverAsm.Commit.X64.sub_toNat (by simp only [BitVec.toNat_ofNat]; omega), h26']
      simp
    refine leaf0b hb hS hA frameCut_mh frameCut_mh2 rfl rfl rfl rfl (by decide) hm hpc okMhMh2 e17 e18
      (fun q hq => ?_) ⟨hmg, h49, W, N, R, rs, ds, ⟨hv', hperm, hruns, hhd, hst', hds⟩, hN, hNR, hN49, h23,
        by rw [h50, ← hds1]; omega, by rw [← hds1]; omega⟩
    simp only [mh2, mcut, List.mem_singleton] at hq
    subst hq
    show (gOf σMh2 (mh.envAt k g st.data) 50).toNat < 66
    omega

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
