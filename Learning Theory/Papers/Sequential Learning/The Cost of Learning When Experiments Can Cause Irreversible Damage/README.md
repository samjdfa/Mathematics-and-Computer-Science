# The Cost of Learning When Experiments Can Cause Irreversible Damage

Saman Farhat

**Papers · M-11**

**Primary subject**  
Learning Theory / Sequential Learning

**Secondary subject**  
Algorithms and Optimization / Discrete Optimization

[Manuscript PDF](The%20Cost%20of%20Learning%20When%20Experiments%20Can%20Cause%20Irreversible%20Damage.pdf)

## Abstract

An experiment can reveal whether an intervention pays and can also permanently destroy the return from a safe action. We compare a learner with an oracle that knows which of two types is present and whether damage has occurred. Both face the same damage-probability limit under each type. The oracle can wait until the final opportunities to intervene. The learner must start testing early enough to use what it learns. We determine the resulting cost as the independent hazard per intervention tends to zero, with the risk limit fixed and the horizon long enough to contain the oracle’s intervention window. When damage is observed, the optimal reward gap grows logarithmically in the reciprocal hazard. Its exact coefficient includes both the immediate cost of an unprofitable test and the future safe rewards that test puts at risk. A finite sequential policy attains the coefficient. With hidden damage, the gap still has logarithmic order if a specified intervention response has a known common frequency after damage that exceeds its frequency under the responsive profitable type. Its exact coefficient in this setting remains open.

## Lean Formalization

**Formalization in progress**. The paper and its Lean companion are versioned independently.

[Lean coverage](Lean/README.md)

## Citation

Saman Farhat. “The Cost of Learning When Experiments Can Cause Irreversible Damage.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
