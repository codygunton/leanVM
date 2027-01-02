import ProverX64V3Clmul.Runtime.Threads.Inv.Table.WKeep

/-!
# Symbolic states over a block's entry memory (`Inv/Table/WBlock.lean`'s terms)

A block's symbolic run keeps the loads of its regions as terms over the entry's memory, and its stores as writes.
A term that reads no written byte (`symSafe`) reads alike under every memory that agrees with the entry's on the
unwritten bytes of the regions (`MemAgW`, `eval_swap`). `BM`: the registers, flags and region bytes of a state are
the run's (`Match` but for the bytes outside the regions). `bm_match`: before a step, a `BM` state with the view's
memory is a `Match` in the environment over the view; `match_bm`: after it, back to `BM` over the entry's memory.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 NativeRustcX64.Sym

/-- The `n` bytes at `off` of region `r` lie in it (sizes `sz`) and no write of `W` covers one. -/
def rdOk (sz : List Nat) (W : List Write) (r off n : Nat) : Bool :=
  (match sz[r]? with | some s => decide (off + n ≤ s) | none => false) &&
    (List.range n).all fun i ↦ (findWrite r (off + i) W).isNone

mutual
/-- The term's loads lie in the regions and read no byte `W` writes. -/
def symSafe (sz : List Nat) (W : List Write) : Sym → Bool
  | .load r off n => rdOk sz W r off n
  | .loadx .. => false
  | .bin _ _ a b => symSafe sz W a && symSafe sz W b
  | .un _ _ a => symSafe sz W a
  | .tern _ _ a b c => symSafe sz W a && symSafe sz W b && symSafe sz W c
  | .ite c a b => sbSafe sz W c && symSafe sz W a && symSafe sz W b
  | _ => true
/-- The condition's loads lie in the regions and read no byte `W` writes. -/
def sbSafe (sz : List Nat) (W : List Write) : SBool → Bool
  | .not b => sbSafe sz W b
  | .and b c | .or b c | .beq b c => sbSafe sz W b && sbSafe sz W c
  | .ite c a b => sbSafe sz W c && sbSafe sz W a && sbSafe sz W b
  | .cmp _ _ a b => symSafe sz W a && symSafe sz W b
  | .msb _ a => symSafe sz W a
  | _ => true
end

/-- The memory `d` agrees with the environment's on the regions' bytes no write of `W` covers. -/
def MemAgW (env : Env) (d : DataMem) (W : List Write) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n, findWrite r i W = none →
    d.get? (b + BitVec.ofNat 64 i) = env.mem0.get? (b + BitVec.ofNat 64 i)

variable [Kraken.Labels]

mutual
theorem eval_swap {env : Env} {d : DataMem} {W : List Write} (h : MemAgW env d W) :
    ∀ v, symSafe (env.regions.map (·.2)) W v = true → v.eval { env with mem0 := d } = v.eval env
  | .load r off n, hv => by
    simp only [symSafe, rdOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none,
      List.getElem?_map] at hv
    obtain ⟨hs, hw⟩ := hv
    cases hr : env.regions[r]? with
    | none => simp [hr] at hs
    | some bn =>
      obtain ⟨b, n'⟩ := bn
      simp only [hr, Option.map_some, decide_eq_true_eq] at hs
      simp only [Sym.eval, Env.load, Env.base, hr, Option.map_some, Option.getD_some]
      congr 2
      exact List.map_congr_left fun i hi ↦ by
        rw [List.mem_range] at hi; rw [h r b n' hr (off + i) (by omega) (hw i hi)]
  | .loadx .., hv => by simp [symSafe] at hv
  | .bin _ _ a b, hv => by
    simp only [symSafe, Bool.and_eq_true] at hv
    simp only [Sym.eval, eval_swap h a hv.1, eval_swap h b hv.2]
  | .un _ _ a, hv => by simp only [symSafe] at hv; simp only [Sym.eval, eval_swap h a hv]
  | .tern _ _ a b c, hv => by
    simp only [symSafe, Bool.and_eq_true] at hv
    simp only [Sym.eval, eval_swap h a hv.1.1, eval_swap h b hv.1.2, eval_swap h c hv.2]
  | .ite c a b, hv => by
    simp only [symSafe, Bool.and_eq_true] at hv
    simp only [Sym.eval, sbeval_swap h c hv.1.1, eval_swap h a hv.1.2, eval_swap h b hv.2]
  | .lit _, _ | .reg _, _ | .var _, _ | .ptr _ _, _ | .label _, _ | .retAddr, _ | .vreg _ _, _ => rfl
theorem sbeval_swap {env : Env} {d : DataMem} {W : List Write} (h : MemAgW env d W) :
    ∀ c, sbSafe (env.regions.map (·.2)) W c = true → c.eval { env with mem0 := d } = c.eval env
  | .not b, hv => by simp only [sbSafe] at hv; simp only [SBool.eval, sbeval_swap h b hv]
  | .and b c, hv | .or b c, hv | .beq b c, hv => by
    simp only [sbSafe, Bool.and_eq_true] at hv
    simp only [SBool.eval, sbeval_swap h b hv.1, sbeval_swap h c hv.2]
  | .ite c a b, hv => by
    simp only [sbSafe, Bool.and_eq_true] at hv
    simp only [SBool.eval, sbeval_swap h c hv.1.1, sbeval_swap h a hv.1.2, sbeval_swap h b hv.2]
  | .cmp _ _ a b, hv => by
    simp only [sbSafe, Bool.and_eq_true] at hv
    simp only [SBool.eval, eval_swap h a hv.1, eval_swap h b hv.2]
  | .msb _ a, hv => by simp only [sbSafe] at hv; simp only [SBool.eval, eval_swap h a hv]
  | .lit _, _ | .flagCF, _ | .flagZF, _ | .flagSF, _ | .flagOF, _ => rfl
end

omit [Kraken.Labels] in
theorem mem_allRegs (r : Reg64) : r ∈ allRegs := by cases r <;> simp [allRegs]

/-- **A block's symbolic state**: no labels, bounds, aliases, known memory or vector registers; writes of region 0
only; every term (registers, flags, written values) reads no written byte. -/
def symOk (S : SState) : Bool :=
  S.labels.isEmpty && S.bounds.isEmpty && S.aliases.isEmpty && S.known.isEmpty && S.vregs.isEmpty &&
    S.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ S.regions.headD 0) && symSafe S.regions S.mem w.v) &&
    allRegs.all (fun r ↦ (S.reg r).all (symSafe S.regions S.mem)) &&
    [S.flags.cf, S.flags.zf, S.flags.sf, S.flags.of].all (fun f ↦ f.all (sbSafe S.regions S.mem))

/-- **A state's registers, flags, direction flag and region bytes are the symbolic state's** in `env`. -/
structure BM (env : Env) (S : SState) (x : MachineData) : Prop where
  regs : ∀ r v, S.reg r = some v → x.regs.get64 r = v.eval env
  flags : FlagsOk env S.flags x.status
  mem : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
    x.dmem.get? (b + BitVec.ofNat 64 i) = memByte env S.mem r b i
  df : x.df = env.df

omit [Kraken.Labels] in
theorem findWrite_mem {r i : Nat} : ∀ {W : List Write} {v : Sym} {t : Nat}, findWrite r i W = some (v, t) →
    ∃ w ∈ W, w.v = v
  | w :: W, v, t, h => by
    simp only [findWrite] at h
    split at h
    · cases h; exact ⟨w, List.mem_cons_self, rfl⟩
    · obtain ⟨w', hw', he⟩ := findWrite_mem h; exact ⟨w', List.mem_cons_of_mem _ hw', he⟩

omit [Kraken.Labels] in
theorem findWrite_none_append {r i : Nat} {W : List Write} : ∀ {V : List Write},
    findWrite r i (V ++ W) = none → findWrite r i W = none
  | [], h => h
  | w :: V, h => by
    simp only [List.cons_append, findWrite] at h
    split at h
    · cases h
    · exact findWrite_none_append h

omit [Kraken.Labels] in
/-- What `symOk` gives of a state's terms. -/
theorem symOk_terms {S : SState} (hok : symOk S = true) :
    (∀ r v, S.reg r = some v → symSafe S.regions S.mem v = true) ∧
    (∀ f ∈ [S.flags.cf, S.flags.zf, S.flags.sf, S.flags.of], ∀ b, f = some b → sbSafe S.regions S.mem b = true) ∧
    (∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ S.regions.headD 0) ∧ symSafe S.regions S.mem w.v = true) ∧
    S.labels = [] ∧ S.bounds = [] ∧ S.aliases = [] ∧ S.known = [] ∧ S.vregs = [] := by
  simp only [symOk, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hl, hb⟩, ha⟩, hk⟩, hv⟩, hw⟩, hr⟩, hf⟩ := hok
  refine ⟨fun r v h ↦ ?_, fun f hf' b hb' ↦ ?_, hw, hl, hb, ha, hk, hv⟩
  · have := hr r (mem_allRegs r); rw [h] at this; simpa using this
  · have := hf f hf'; rw [hb'] at this; simpa using this

/-- The written value at a byte reads alike. -/
theorem memByte_swap {env : Env} {d : DataMem} {S : SState} (hok : symOk S = true)
    (hsz : env.regions.map (·.2) = S.regions) (h : MemAgW env d S.mem) {r i : Nat} {v : Sym} {t : Nat}
    (hw : findWrite r i S.mem = some (v, t)) : v.eval { env with mem0 := d } = v.eval env := by
  obtain ⟨w, hwm, rfl⟩ := findWrite_mem hw
  exact eval_swap h _ (hsz ▸ ((symOk_terms hok).2.2.1 w hwm).2)

/-- **Before a step**: a `BM` state, its memory replaced by `d` that agrees on the regions' bytes (written or not), is
a `Match` in the environment over `d`. -/
theorem bm_match {env : Env} {S : SState} {x : MachineData} {d : DataMem} (hb : BM env S x)
    (hag : MemAgW env d S.mem)
    (hw : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      d.get? (b + BitVec.ofNat 64 i) = x.dmem.get? (b + BitVec.ofNat 64 i))
    (hok : symOk S = true) (hsz : env.regions.map (·.2) = S.regions)
    (hrg : ∀ (r n : Nat), S.regions[r]? = some n → ∃ b, env.regions[r]? = some (b, n))
    (hro : S.roRegions = env.roRegions) : Match { env with mem0 := d } S { x with dmem := d } := by
  obtain ⟨hr, hf, -, hl, hbd, ha, hk, hv⟩ := symOk_terms hok
  have hfl : ∀ f ∈ [S.flags.cf, S.flags.zf, S.flags.sf, S.flags.of], ∀ b, f = some b →
      SBool.eval { env with mem0 := d } b = SBool.eval env b := fun f hfm b hb' ↦
    sbeval_swap hag b (hsz ▸ hf f hfm b hb')
  obtain ⟨h1, h2, h3, h4⟩ := hb.flags
  exact {
    regs := fun r v hv' ↦ (hb.regs r v hv').trans (eval_swap hag v (hsz ▸ hr r v hv')).symm
    flags := ⟨fun b hb' ↦ (h1 b hb').trans (hfl _ (by simp) b hb').symm,
      fun b hb' ↦ (h2 b hb').trans (hfl _ (by simp) b hb').symm,
      fun b hb' ↦ (h3 b hb').trans (hfl _ (by simp) b hb').symm,
      fun b hb' ↦ (h4 b hb').trans (hfl _ (by simp) b hb').symm⟩
    regions := hrg
    mem := fun r b n hr' i hi ↦ by
      show d.get? _ = memByte { env with mem0 := d } S.mem r b i
      cases hf' : findWrite r i S.mem with
      | none => simp [memByte, hf']
      | some vt =>
        obtain ⟨v, t⟩ := vt
        rw [hw r b n hr' i hi, hb.mem r b n hr' i hi]
        simp only [memByte, hf', memByte_swap hok hsz hag hf']
    labels := fun l r h' ↦ by simp [hl] at h'
    bounds := fun x n h' ↦ by simp [hbd] at h'
    aliases := fun x r o h' ↦ by simp [ha] at h'
    outside := fun _ _ ↦ rfl
    known := fun w hw' ↦ by simp [hk] at hw'
    roRegions := hro
    vregs := fun r ls h' ↦ by simp [SState.vreg, hv, vlookup] at h'
    df := hb.df }

/-- **After a step**: a `Match` over `d`, which agrees with the entry's memory off the writes of an earlier state
whose writes are a suffix of this one's, is a `BM` over the entry's memory. -/
theorem match_bm {env : Env} {S S' : SState} {x : MachineData} {d : DataMem}
    (hm : Match { env with mem0 := d } S' x) (hag : MemAgW env d S.mem) (hsuf : S.mem <:+ S'.mem)
    (hok : symOk S' = true) (hsz : env.regions.map (·.2) = S'.regions) : BM env S' x := by
  obtain ⟨V, hV⟩ := hsuf
  have hag' : MemAgW env d S'.mem := fun r b n hr i hi hn ↦
    hag r b n hr i hi (findWrite_none_append (hV ▸ hn))
  obtain ⟨hr, hf, -, -⟩ := symOk_terms hok
  obtain ⟨h1, h2, h3, h4⟩ := hm.flags
  have hfl : ∀ f ∈ [S'.flags.cf, S'.flags.zf, S'.flags.sf, S'.flags.of], ∀ b, f = some b →
      SBool.eval { env with mem0 := d } b = SBool.eval env b := fun f hfm b hb' ↦
    sbeval_swap hag' b (hsz ▸ hf f hfm b hb')
  refine ⟨fun r v hv ↦ (hm.regs r v hv).trans (eval_swap hag' v (hsz ▸ hr r v hv)),
    ⟨fun b hb' ↦ (h1 b hb').trans (hfl _ (by simp) b hb'), fun b hb' ↦ (h2 b hb').trans (hfl _ (by simp) b hb'),
      fun b hb' ↦ (h3 b hb').trans (hfl _ (by simp) b hb'), fun b hb' ↦ (h4 b hb').trans (hfl _ (by simp) b hb')⟩,
    fun r b n hr' i hi ↦ ?_, hm.df⟩
  rw [hm.mem r b n hr' i hi]
  cases hf' : findWrite r i S'.mem with
  | none => simp only [memByte, hf']; exact hag' r b n hr' i hi hf'
  | some vt =>
    obtain ⟨v, t⟩ := vt
    simp only [memByte, hf', memByte_swap hok hsz hag' hf']

end ProverAsm.Threads.Inv
